package io.github.hnashisei.xwav;
import android.app.*;
import android.content.Intent;
import android.os.*;
import android.content.pm.ServiceInfo;
import org.json.JSONObject;
import java.io.*;
import java.net.*;
import java.nio.charset.StandardCharsets;

public class SyncService extends Service {
    private static final String CHANNEL="xwav_sync", KEY="AIzaSyDBXgzBUuGZeAuNPUOWe9iktIzda79ghsA";
    private static final String DB="https://xwav-553ad-default-rtdb.asia-southeast1.firebasedatabase.app";
    private static final int ID=41;
    public static volatile boolean running=false;
    public static volatile String status="停止中";
    private volatile boolean stopped=false;
    private volatile HttpURLConnection connection;
    private Thread worker;
    private String uid, token, refreshToken;
    private long refreshAt;
    private volatile String lastUpdate="";
    private final Handler main=new Handler(Looper.getMainLooper());
    @Override public IBinder onBind(Intent i){return null;}
    @Override public void onCreate(){
        super.onCreate(); NotificationManager nm=getSystemService(NotificationManager.class);
        nm.createNotificationChannel(new NotificationChannel(CHANNEL,"XWAV 接続状態",NotificationManager.IMPORTANCE_LOW));
    }
    private Notification notification(String message){
        PendingIntent open=PendingIntent.getActivity(this,1,new Intent(this,MainActivity.class),PendingIntent.FLAG_IMMUTABLE|PendingIntent.FLAG_UPDATE_CURRENT);
        PendingIntent stop=PendingIntent.getService(this,2,new Intent(this,SyncService.class).setAction("STOP"),PendingIntent.FLAG_IMMUTABLE|PendingIntent.FLAG_UPDATE_CURRENT);
        return new Notification.Builder(this,CHANNEL).setContentTitle("XWAV バックグラウンド同期").setContentText(message)
            .setSmallIcon(android.R.drawable.stat_notify_sync).setContentIntent(open).setOngoing(true).setOnlyAlertOnce(true)
            .addAction(new Notification.Action.Builder(null,"停止",stop).build()).build();
    }
    private void publish(String message){
        main.post(()->{if(stopped)return; status=message+(lastUpdate.isEmpty()?"":"\n最終受信："+lastUpdate);
            getSystemService(NotificationManager.class).notify(ID,notification(message));});
    }
    @Override public int onStartCommand(Intent i,int flags,int id){
        if(i!=null&&"STOP".equals(i.getAction())){stopSelf();return START_NOT_STICKY;}
        if(worker!=null)return START_NOT_STICKY;
        if(i==null||i.getStringExtra("email")==null||i.getStringExtra("password")==null){stopSelf();return START_NOT_STICKY;}
        stopped=false;running=true;status="認証中";
        if(Build.VERSION.SDK_INT>=29)startForeground(ID,notification(status),ServiceInfo.FOREGROUND_SERVICE_TYPE_DATA_SYNC);
        else startForeground(ID,notification(status));
        final String email=i.getStringExtra("email"), pass=i.getStringExtra("password");
        i.removeExtra("password");i.removeExtra("email");
        worker=new Thread(()->runSync(email,pass),"xwav-sync");worker.start();
        return START_NOT_STICKY;
    }
    private static String enc(String v)throws Exception{return URLEncoder.encode(v,"UTF-8");}
    private HttpURLConnection open(String url)throws Exception{
        if(stopped)throw new InterruptedException();
        HttpURLConnection c=(HttpURLConnection)new URL(url).openConnection();
        c.setConnectTimeout(15000);c.setReadTimeout(75000);c.setInstanceFollowRedirects(false);connection=c;
        if(stopped){c.disconnect();throw new InterruptedException();}
        return c;
    }
    private static class HttpFailure extends IOException { final int code; HttpFailure(int code){this.code=code;} }
    private JSONObject post(String url,String type,String body)throws Exception{
        HttpURLConnection c=open(url);
        try{
            c.setRequestMethod("POST");c.setDoOutput(true);c.setRequestProperty("Content-Type",type);
            try(OutputStream out=c.getOutputStream()){out.write(body.getBytes(StandardCharsets.UTF_8));}
            int code=c.getResponseCode();if(code!=200)throw new HttpFailure(code);
            try(BufferedReader r=new BufferedReader(new InputStreamReader(c.getInputStream(),StandardCharsets.UTF_8))){
                StringBuilder b=new StringBuilder();String line;while((line=r.readLine())!=null){b.append(line);if(b.length()>1000000)throw new IOException("response size");}
                return new JSONObject(b.toString());
            }
        }finally{c.disconnect();if(connection==c)connection=null;}
    }
    private void authenticate(String email,String password)throws Exception{
        JSONObject body=new JSONObject().put("email",email).put("password",password).put("returnSecureToken",true);
        JSONObject result=post("https://identitytoolkit.googleapis.com/v1/accounts:signInWithPassword?key="+KEY,"application/json",body.toString());
        uid=result.getString("localId");token=result.getString("idToken");refreshToken=result.getString("refreshToken");
        refreshAt=SystemClock.elapsedRealtime()+Math.max(1000,Math.min(3000000,Long.parseLong(result.getString("expiresIn"))*1000-60000));
    }
    private void renew()throws Exception{
        JSONObject result=post("https://securetoken.googleapis.com/v1/token?key="+KEY,"application/x-www-form-urlencoded","grant_type=refresh_token&refresh_token="+enc(refreshToken));
        if(!uid.equals(result.getString("user_id")))throw new SecurityException();
        token=result.getString("id_token");refreshToken=result.getString("refresh_token");
        refreshAt=SystemClock.elapsedRealtime()+Math.max(1000,Math.min(3000000,Long.parseLong(result.getString("expires_in"))*1000-60000));
    }
    private void stream()throws Exception{
        HttpURLConnection c=open(DB+"/users/"+enc(uid)+"/settings.json?auth="+enc(token));
        try{
            c.setRequestProperty("Accept","text/event-stream");c.setRequestProperty("Cache-Control","no-cache");
            int code=c.getResponseCode();
            if(code==307){
                String loc=c.getHeaderField("Location");
                if(loc==null)throw new IOException("redirect");
                URI u=URI.create(loc);
                String h=u.getHost();
                if(!"https".equalsIgnoreCase(u.getScheme())||h==null||!(h.endsWith(".firebasedatabase.app")||h.endsWith(".firebaseio.com")))throw new SecurityException();
                c.disconnect();c=open(loc);c.setRequestProperty("Accept","text/event-stream");code=c.getResponseCode();
            }
            if(code!=200)throw new HttpFailure(code);
            try(BufferedReader reader=new BufferedReader(new InputStreamReader(c.getInputStream(),StandardCharsets.UTF_8))){
                String line,event="";boolean connected=false;
                while(!stopped && SystemClock.elapsedRealtime()<refreshAt && (line=reader.readLine())!=null){
                    if(line.startsWith("event:"))event=line.substring(6).trim();
                    else if(line.isEmpty()){
                        if("cancel".equals(event))throw new HttpFailure(403);
                        if("auth_revoked".equals(event)){refreshAt=0;return;}
                        if("put".equals(event)||"patch".equals(event)){
                            lastUpdate=new java.text.SimpleDateFormat("MM/dd HH:mm:ss",java.util.Locale.JAPAN).format(new java.util.Date());
                            publish("接続中・設定受信済み");connected=true;
                        } else if("keep-alive".equals(event)&&!connected){publish("接続中");connected=true;}
                        event="";
                    }
                }
            }
        }finally{c.disconnect();if(connection==c)connection=null;}
    }
    private void runSync(String email,String password){
        try{authenticate(email,password);}
        catch(Exception e){finishWith("認証できません。通信・アカウントを確認してください。");return;}
        email=null;password=null;
        long retry=1000;
        while(!stopped){
            try{
                if(SystemClock.elapsedRealtime()>=refreshAt)renew();
                stream();
                if(stopped)break;
                if(SystemClock.elapsedRealtime()>=refreshAt){retry=1000;continue;}
            }catch(HttpFailure e){
                if(e.code==401){refreshAt=0;}
                else if(e.code==403||e.code==400){finishWith("接続権限または認証が無効です。再ログインしてください。");return;}
            }catch(SecurityException e){finishWith("接続先の検証に失敗しました。");return;}
            catch(Exception ignored){}
            if(stopped)break;
            publish("切断・自動再接続中");
            try{Thread.sleep(retry);}catch(InterruptedException e){break;}
            retry=Math.min(60000,retry*2);
        }
    }
    private void finishWith(String message){
        main.post(()->{if(!stopped){status=message;stopSelf();}});
    }
    @Override public void onTimeout(int startId,int fgsType){status="OSの同期時間制限により停止しました。";stopSelf();}
    @Override public void onDestroy(){
        stopped=true;running=false;if(status.startsWith("接続")||status.startsWith("切断")||status.equals("認証中"))status="停止中";
        main.removeCallbacksAndMessages(null);
        if(worker!=null)worker.interrupt();
        HttpURLConnection c=connection;if(c!=null)new Thread(c::disconnect).start();
        stopForeground(STOP_FOREGROUND_REMOVE);super.onDestroy();
    }
}
