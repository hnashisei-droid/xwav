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
    private static class HttpFailure extends IOException {
        final int code; final String reason;
        HttpFailure(int code){this(code,"");}
        HttpFailure(int code,String reason){this.code=code;this.reason=reason;}
    }
    // Never expose raw response bodies, credentials, or request URLs in UI/logs.
    private static String errorReason(HttpURLConnection c){
        try(InputStream in=c.getErrorStream()){
            if(in==null)return "";
            ByteArrayOutputStream bytes=new ByteArrayOutputStream();
            byte[] buffer=new byte[1024]; int n;
            while((n=in.read(buffer))!=-1){if(bytes.size()+n>65536)return "";bytes.write(buffer,0,n);}
            JSONObject error=new JSONObject(bytes.toString("UTF-8")).optJSONObject("error");
            if(error==null)return "";
            org.json.JSONArray details=error.optJSONArray("details");
            if(details!=null)for(int i=0;i<details.length();i++){
                JSONObject item=details.optJSONObject(i);
                String reason=item==null?"":item.optString("reason");
                if(reason.matches("[A-Z][A-Z0-9_]{2,80}"))return reason;
            }
            String message=error.optString("message").split("[: ]",2)[0];
            return message.matches("[A-Z][A-Z0-9_]{2,80}")?message:"";
        }catch(Exception ignored){return "";}
    }
    private static String authMessage(Exception e){
        if(e instanceof HttpFailure){
            HttpFailure f=(HttpFailure)e;
            String note;
            switch(f.reason){
                case "INVALID_LOGIN_CREDENTIALS": case "INVALID_PASSWORD": case "EMAIL_NOT_FOUND":
                    note="メールアドレスまたはパスワードが一致しません。ブラウザ版と同じ情報を確認してください。";break;
                case "INVALID_EMAIL":note="メールアドレスの形式を確認してください。";break;
                case "USER_DISABLED":note="アカウントが無効になっています。";break;
                case "TOO_MANY_ATTEMPTS_TRY_LATER":note="試行回数が多すぎます。時間をおいて再試行してください。";break;
                case "OPERATION_NOT_ALLOWED":note="Firebaseでメール・パスワード認証が許可されていません。";break;
                case "API_KEY_HTTP_REFERRER_BLOCKED":case "API_KEY_ANDROID_APP_BLOCKED":case "API_KEY_SERVICE_BLOCKED":case "API_KEY_INVALID":case "API_KEY_EXPIRED":
                    note="Firebase APIキーの利用制限または設定を確認する必要があります。";break;
                default:note=f.code==403?"Firebaseからアクセスを拒否されました。APIキーの制限を確認してください。":"Firebaseの認証要求が失敗しました。";
            }
            return "ログイン失敗：HTTP "+f.code+(f.reason.isEmpty()?"":" / "+f.reason)+"\n"+note;
        }
        if(e instanceof javax.net.ssl.SSLException)return "ログイン失敗：TLS通信エラー。端末の日時・ネットワークを確認してください。";
        if(e instanceof UnknownHostException)return "ログイン失敗：DNSエラー。ネット接続を確認してください。";
        if(e instanceof SocketTimeoutException)return "ログイン失敗：通信タイムアウト。";
        if(e instanceof org.json.JSONException)return "ログイン失敗：認証応答の形式が不正です。";
        return "ログイン失敗："+e.getClass().getSimpleName()+"。ネット接続を確認してください。";
    }
    private JSONObject post(String url,String type,String body)throws Exception{
        HttpURLConnection c=open(url);
        try{
            c.setRequestMethod("POST");c.setDoOutput(true);c.setRequestProperty("Content-Type",type+"; charset=UTF-8");c.setRequestProperty("Accept","application/json");
            try(OutputStream out=c.getOutputStream()){out.write(body.getBytes(StandardCharsets.UTF_8));}
            int code=c.getResponseCode();if(code!=200)throw new HttpFailure(code,errorReason(c));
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
        for(int attempt=0;;attempt++){
            try{authenticate(email,password);break;}
            catch(Exception e){
                boolean temporary=e instanceof SocketTimeoutException||e instanceof UnknownHostException||
                    (e instanceof HttpFailure&&((HttpFailure)e).code>=500);
                if(stopped)return;
                if(!temporary||attempt>=2){finishWith(authMessage(e));return;}
                publish("認証通信を再試行中");
                try{Thread.sleep(1000L<<attempt);}catch(InterruptedException interrupted){return;}
            }
        }
        publish("認証成功・クラウド接続確認中");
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
                else if(e.code==403||e.code==400){finishWith("同期失敗：HTTP "+e.code+"。接続権限または認証更新を確認してください。");return;}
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
