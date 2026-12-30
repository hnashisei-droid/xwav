// Versioned waveform vocabulary, 10 ms symbols, two independently interleaved copies.
const pilot='301320021313220130200311023321001213320123'.split('').map(Number);
const sym4=Array.from({length:128},(_,i)=>{
 let parity=n=>{n^=n>>4;n^=n>>2;return (n^(n>>1))&1};
 return 2*parity(i&121)+parity(i&91)
});
function hop(i){return i<42?0:((i*37+(i*i%43))%7)}
function perm(i,r){return (i*(r?139:113)+r*377)%2880}
async function encode4(o){
 let f=o.frequency, b=bands.map(n=>!f.bands.includes(n)?0:f.band_signs[n]==='正のみ'?1:f.band_signs[n]==='負のみ'?2:3).join('');
 // Keep recordings with only the old 57 waveforms readable by v341.
 let hasSpace=f.waves.includes(allWaveSpaceChoice);
 let extended=f.waves.some(n=>!v341WaveChoices.includes(n));
 let vocabulary=hasSpace?basicWaveChoices:extended?v342WaveChoices:v341WaveChoices;
 let w=vocabulary.map(n=>+f.waves.includes(n)).join('');
 let j=[hasSpace?9:extended?8:7,f.bit,b,w,f.basic_waves.includes(noWaveChoice),o.studio];
 if(hasSpace)j.push(f.wave_space_mix===true);
 let z=new Uint8Array(await new Response(new Blob([JSON.stringify(j)]).stream().pipeThrough(new CompressionStream('gzip'))).arrayBuffer());
 if(z.length>357)throw Error('設定が透かしの容量を超えました。BITの文字数を減らしてください。');
 let bytes=new Uint8Array(360);bytes.set([z.length>>8,z.length&255]);bytes.set(z,2);
 let state=0,coded=Uint8Array.from({length:2880},(_,i)=>{
 state=(state*2+((bytes[i>>3]>>(7-i%8))&1))&127;return sym4[state]});
 let out=[];
 for(let r=0;r<2;r++){out.push(...pilot.slice(0,42));for(let i=0;i<2880;i++)out.push(coded[perm(i,r)]^(i%4))}
 out.size=z.length;return out
}
function embed4(raw,v,t,gain){
 for(let i=0;i<t.length;i++){
 let p=44+1920*i,e=0;
 for(let j=0;j<480;j++)e+=v.getInt16(p+j*4,true)**2;
 let amp=gain*Math.min(75,Math.sqrt(e/480)*.025);
 let freq=43+7*t[i]+hop(i%2922);
 for(let j=0;j<480;j++){
 let d=amp*Math.sin(2*Math.PI*freq*j/480)*Math.min(1,j/60,(479-j)/60);
 for(let k=p+j*4;k<p+j*4+4;k+=2)v.setInt16(k,Math.max(-32768,Math.min(32767,Math.round(v.getInt16(k,true)+d))),true)
 }}
 return new Blob([raw],{type:'audio/wav'})
}
const coef4=Array.from({length:28},(_,k)=>2*Math.cos(2*Math.PI*(43+k)/480));
function scan4(x,p,h,res){
 let best=-1,win=0,sum=0;
 for(let k=0;k<4;k++){
 let a=0,b=0,c=coef4[h+k*7];
 for(let j=p+45;j<p+435;j++){let t=x[j]+c*a-b;b=a;a=t}
 let y=Math.sqrt(Math.max(0,a*a+b*b-c*a*b));sum+=y;res[k]=y;
 if(y>best){best=y;win=k}
 }
 for(let k=0;k<4;k++)res[k]/=sum+1e-6;
 return win
}
async function viterbi4(metrics){
 let hist=new Uint8Array(2880*64),a=new Float64Array(64),b=a.slice();a.fill(-1e8);a[0]=0;
 for(let i=0;i<2880;i++){
 for(let s=0;s<64;s++){
 let k=s>>1,u=a[k]+metrics[i*4+sym4[s]],v=a[k+32]+metrics[i*4+sym4[s+64]];
 hist[i*64+s]=v>u?k+32:k;b[s]=Math.max(u,v)
 }[a,b]=[b,a]}
 let bytes=new Uint8Array(360),s=0;
 for(let i=2879;i>=0;i--){bytes[i>>3]|=(s&1)<<(7-i%8);s=hist[i*64+s]}
 let n=256*bytes[0]+bytes[1];if(n>357||bytes[2]!==31||bytes[3]!==139)return;
 try{
 let j=JSON.parse(await new Response(new Blob([bytes.slice(2,n+2)]).stream().pipeThrough(new DecompressionStream('gzip'))).text());
 let [ver,bit,b,w]=j;
 const vocabulary=ver===9?basicWaveChoices:ver===8?v342WaveChoices:v341WaveChoices;
 if(![4,6,7,8,9].includes(ver)||typeof b!=="string"||typeof w!=="string"||b.length!==bands.length||w.length!==vocabulary.length||!/^[0123]+$/.test(b)||!/^[01]+$/.test(w))return;
 const explicitUnshaped=ver===7||ver===8||ver===9;
 if(ver===9&&(typeof j[6]!=='boolean'||w[vocabulary.indexOf(allWaveSpaceChoice)]!=='1'))return;
 if(explicitUnshaped&&typeof j[4]!=='boolean')return;
 // Legacy packets contain retired color fields at slots 4–6. Ignore them.
 const unshaped=explicitUnshaped?j[4]:!w.includes('1');
 const studio=explicitUnshaped?j[5]:ver===6?j[7]:null;
 let f={bit,bands:[],band_signs:{},basic_waves:vocabulary.filter((_,i)=>w[i]==='1'),wave_space_mix:ver===9&&j[6]};
 if(unshaped)f.basic_waves.push(noWaveChoice);
 bands.forEach((name,i)=>{if(+b[i]){f.bands.push(name);f.band_signs[name]=['','正のみ','負のみ','両方'][+b[i]]}});
 return {frequency:normalizeFrequency(f),studio:ver===6||explicitUnshaped?check334(studio):null}
 }catch{return}
}
async function read4(x){
 let hits=[],tmp=new Float32Array(4);
 for(let phase=0;phase<480;phase+=120){
 let tones=Uint8Array.from({length:Math.max(0,Math.floor((x.length-phase)/480))},(_,i)=>scan4(x,phase+480*i,0,tmp));
 for(let i=0;i+2922<=tones.length;i++){
 let score=0;for(let j=0;j<42;j++)score+=+(tones[i+j]===pilot[j]);
 if(score>=26)hits.push([score,i*480+phase])
 }}
 let sums=[new Float32Array(11520),new Float32Array(11520)];
 for(let [,p] of hits.sort((a,b)=>b[0]-a[0]).slice(0,24)){
 let m=[new Float32Array(11520),new Float32Array(11520)];
 for(let i=0;i<2880;i++){
 scan4(x,p+(i+42)*480,hop(i+42),tmp);
 for(let r=0;r<2;r++)for(let k=0;k<4;k++)m[r][4*perm(i,r)+k]=tmp[k^(i%4)]
 }
 for(let r=0;r<2;r++){
 let o=await viterbi4(m[r]);if(o)return o;
 for(let i=0;i<11520;i++)sums[r][i]+=m[r][i];
 o=await viterbi4(sums[r]);if(o)return o
 }}
}

const sources334={star:'Starbell.mp3',koharu:'Koharu.wav',kaze:'KazewataruMori.wav',obs:'OBS_audio_58s.m4a'};
function check334(s){
 if(!s||!Object.hasOwn(sources334,s.track)||typeof s.track!=='string'||![s.trans,s.abs].every(x=>Number.isFinite(x)&&x>=0&&x<=100)||s.trans+s.abs>100)
  throw Error('透過率と吸収率を合計100％以内で入力してください。');
 return {track:s.track,trans:s.trans,abs:s.abs};
}
function display334(s){
 const {track,trans,abs}=check334(s);
 $('track334').value=track;$('trans334').value=trans;$('abs334').value=abs;
 $('ref334').value=remaining(trans,abs)+'%';
}
function get334(){
 return check334({track:$('track334').value,trans:$('trans334').valueAsNumber,abs:$('abs334').valueAsNumber});
}
function persist334(){
 try{localStorage.setItem('xwav-studio',JSON.stringify(get334()))}catch{}
}
try{display334(JSON.parse(localStorage.getItem('xwav-studio')))}catch{}
function recipe334(live=false){
 return {frequency:normalizeFrequency(fstate),studio:get334(),gain:live?10**((Number($('lmLevel').value)+58)/20):1,signal:!live||$('lmEnable').checked};
}
// A finite example from the arbitrary-waveform space. Independent random
// spectral amplitude/phase vectors are summed with different spectral slopes;
// conjugate symmetry gives a real, band-limited PCM waveform.
let waveSpaceTable;
function buildWaveSpaceTable(){
 if(waveSpaceTable)return waveSpaceTable;
 const N=65536,fs=48000,re=new Float64Array(N),im=new Float64Array(N);
 let seed=0x58415734;
 function random(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)/4294967296}
 const lo=Math.ceil(20*N/fs),hi=Math.floor(20000*N/fs);
 for(let j=0;j<8;j++){
  const slope=(j-3.5)/5;
  const real=new Float64Array(hi-lo+1),imag=new Float64Array(real.length);
  let energy=0;
  for(let k=lo;k<=hi;k++){
   const a=random()*Math.pow(k*fs/N/1000,slope),phase=2*Math.PI*random(),i=k-lo;
   real[i]=a*Math.cos(phase);imag[i]=a*Math.sin(phase);energy+=a*a;
  }
  const weight=1/Math.sqrt(energy);
  for(let k=lo;k<=hi;k++){
   re[k]+=real[k-lo]*weight;im[k]+=imag[k-lo]*weight;
  }
 }
 for(let k=lo;k<=hi;k++){re[N-k]=re[k];im[N-k]=-im[k]}
 // In-place inverse FFT (radix 2).
 for(let i=1,j=0;i<N;i++){
  let bit=N>>1;for(;j&bit;bit>>=1)j^=bit;j^=bit;
  if(i<j){[re[i],re[j]]=[re[j],re[i]];[im[i],im[j]]=[im[j],im[i]]}
 }
 for(let len=2;len<=N;len*=2){
  const half=len/2,angle=2*Math.PI/len,cr=Math.cos(angle),ci=Math.sin(angle);
  for(let start=0;start<N;start+=len){
   let wr=1,wi=0;
   for(let j=0;j<half;j++){
    const a=start+j,b=a+half,r=re[b]*wr-im[b]*wi,t=re[b]*wi+im[b]*wr;
    re[b]=re[a]-r;im[b]=im[a]-t;re[a]+=r;im[a]+=t;
    const next=wr*cr-wi*ci;wi=wr*ci+wi*cr;wr=next;
   }
  }
 }
 let peak=0;for(const x of re)peak=Math.max(peak,Math.abs(x));
 const gain=10**(-54/20)/peak;
 waveSpaceTable=Float32Array.from(re,x=>x*gain);
 return waveSpaceTable;
}
let cached334;
async function render334(o){
 const track=o.studio.track;
 const packet=o.signal?await encode4(o):null;
 if(cached334?.track!==track){
  const response=await fetch('./'+sources334[track]+'?v=334');
  if(!response.ok)throw Error('音源を取得できません。');
  const buffer=await new OfflineAudioContext(2,1,48000).decodeAudioData(await response.arrayBuffer());
  cached334={track,buffer};
 }
 const buffer=cached334.buffer;
 // The new 48-second source must not be truncated or padded with silence.
 // Keep a whole number of musical loops when the two-copy packet needs more time.
 const nativeLoop=track==='kaze';
 const frames=nativeLoop?buffer.length*(packet?Math.max(1,Math.ceil(packet.length*480/buffer.length)):1):track==='koharu'?2880000:2805600;
 const raw=new Uint8Array(44+4*frames),v=new DataView(raw.buffer);
 const overlay=o.frequency.wave_space_mix?buildWaveSpaceTable():null;
 const mixPeak=10**(-54/20);
 raw.set(atob('UklGRgAAAABXQVZFZm10IBAAAAABAAIAgLsAAADuAgAEABAAZGF0YQAAAAA=').split('').map(c=>c.charCodeAt(0)));
 v.setUint32(4,raw.length-8,true);v.setUint32(40,raw.length-44,true);
 for(let c=0;c<2;c++){
  const samples=buffer.getChannelData(Math.min(c,buffer.numberOfChannels-1));
  for(let i=0;i<frames;i++){
   const sample=samples[nativeLoop?i%buffer.length:i]||0;
   // 16-bit PCM decoded to +/-1 uses 32768; preserve original samples when unmarked.
   // Preserve unmodified source exactly unless the optional signal is enabled.
   // Reserve just enough headroom and fade the overlay at the audio-loop seam.
   const gain=overlay?Math.min(1,i/480,(frames-1-i)/480):0;
   const mixed=overlay?sample*(1-mixPeak)+overlay[i%overlay.length]*gain:sample;
   const pcm=Math.round(mixed*(nativeLoop?32768:32767));
   v.setInt16(44+4*i+2*c,Math.max(-32768,Math.min(32767,pcm)),true);
  }
 }
 if(packet)return embed4(raw,v,packet,o.gain);
 return new Blob([raw],{type:'audio/wav'});
}
let url334='',made334='',pending334;
function refresh334(){
 let key='';
 try{
  const s=get334();$('ref334').value=remaining(s.trans,s.abs)+'%';
  key=JSON.stringify(recipe334());
  $('summary334').textContent=fstate.bands.length+' 帯域　／　'+fstate.waves.filter(n=>n!==allWaveSpaceChoice).length+' 波形'+(fstate.waves.includes(allWaveSpaceChoice)?' ＋ 全波形空間（仮想）':'')+(fstate.wave_space_mix?' ＋ 有限近似信号':'')+(fstate.basic_waves.includes(noWaveChoice)?' ＋ 波形なし':'')+'　／　BIT '+(fstate.bit===null?'設定なし':fstate.bit);
 }catch(e){$('ref334').value='—';$('summary334').textContent=e.message}
 if(url334&&made334!==key){
  const a=$('preview334');a.pause();a.hidden=true;a.removeAttribute('src');a.load();
  URL.revokeObjectURL(url334);url334='';$('save334').disabled=true;
  $('result334').textContent='設定が変わりました。試聴・保存にはもう一度作成してください。';
 }
}
$('studio').oninput=()=>{persist334();refresh334()};
document.addEventListener('xwav-cloud-applied',refresh334);
for(const evt of ['input','click','change'])$('freq').addEventListener(evt,()=>queueMicrotask(refresh334));
refresh334();
$('make').onclick=async()=>{
 const msg=$('result334');$('make').disabled=true;
 try{
  const o=recipe334(),key=JSON.stringify(o);msg.textContent='音源を作成中…';
  const blob=await render334(o);
  if(key!==JSON.stringify(recipe334()))throw Error('設定が変わりました。もう一度作成してください。');
  if(url334)URL.revokeObjectURL(url334);
  made334=key;url334=URL.createObjectURL(blob);
  const a=$('preview334');a.src=url334;a.hidden=false;$('save334').disabled=false;
  msg.textContent='作成完了　48 kHz ステレオ ・ '+((blob.size-44)/192000).toFixed(2)+'秒 ・ 設定を2回記録しました。';
 }catch(e){msg.textContent=e.message}finally{$('make').disabled=false}
};
$('save334').onclick=()=>{
 refresh334();if(!url334)return;
 const a=el('a');a.href=url334;a.download='XWAV-344-'+get334().track+'.wav';a.click();
};
$('record334').onchange=()=>{pending334=null;$('apply334').hidden=true;$('found334').textContent=''};
$('read334').onclick=async()=>{
 const picker=$('record334'),msg=$('found334');picker.onchange();picker.disabled=$('read334').disabled=true;
 try{
  const file=picker.files[0];if(!file||file.size>60000000)throw Error('60MB以内の録音を選んでください。');
  msg.textContent='読み取り中…';
  const buffer=await new OfflineAudioContext(2,1,48000).decodeAudioData(await file.arrayBuffer());
  pending334=await read4(buffer.getChannelData(0).subarray(0,48000*150));
  if(!pending334)throw Error('記録を復元できません。通常速度で長めに録音してください。');
  const s=pending334.studio;
  msg.textContent=(s?'透過 '+s.trans+'%　吸収 '+s.abs+'%　反射 '+remaining(s.trans,s.abs)+'%':'旧形式のため音源と割合は変更しません。')+'\n'+JSON.stringify(pending334,null,2);
  $('apply334').hidden=false;
 }catch(e){msg.textContent=e.message}finally{picker.disabled=$('read334').disabled=false}
};
$('apply334').onclick=()=>{
 if(!pending334||!confirm('現在の設定を変更します。ログイン中は同期先にも反映されます。'))return;
 if(pending334.studio){display334(pending334.studio);persist334()}
 fstate=pending334.frequency;saveFreq();cloudFrequencyRefresh.forEach(fn=>fn());refresh334();
 $('freq').dispatchEvent(new Event('change',{bubbles:true}));
 $('apply334').hidden=true;$('found334').textContent='設定を反映しました。';
};
