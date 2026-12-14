package io.github.hnashisei.xwav;
import android.Manifest;
import android.app.Activity;
import android.os.Bundle;
import android.os.Build;
import android.os.Handler;
import android.os.Looper;
import android.content.Intent;
import android.content.pm.PackageManager;
import android.net.Uri;
import android.text.InputType;
import android.widget.*;

public class MainActivity extends Activity {
    private EditText email, password;
    private TextView status;
    private Button start, stop;
    private final Handler handler = new Handler(Looper.getMainLooper());
    private final Runnable refresh = new Runnable() {
        public void run() {
            status.setText(SyncService.status);
            start.setEnabled(!SyncService.running);
            stop.setEnabled(SyncService.running);
            handler.postDelayed(this, 1000);
        }
    };
    @Override public void onCreate(Bundle saved) {
        super.onCreate(saved);
        LinearLayout layout = new LinearLayout(this);
        layout.setOrientation(LinearLayout.VERTICAL);
        int pad=(int)(20*getResources().getDisplayMetrics().density);
        layout.setPadding(pad,pad,pad,pad);
        ScrollView scroll=new ScrollView(this); scroll.addView(layout); setContentView(scroll);
        TextView title=new TextView(this); title.setText("XWAV Android v0.2 — バックグラウンド同期"); title.setTextSize(23); layout.addView(title);
        TextView note=new TextView(this);
        note.setText("既存のXWAVアカウントでクラウドの設定を受信します。設定編集はブラウザ版から行います。パスワードは保存しません。");
        layout.addView(note);
        email=new EditText(this); email.setHint("メールアドレス"); email.setInputType(InputType.TYPE_CLASS_TEXT|InputType.TYPE_TEXT_VARIATION_EMAIL_ADDRESS); email.setSingleLine(true); layout.addView(email);
        password=new EditText(this); password.setHint("パスワード"); password.setInputType(InputType.TYPE_CLASS_TEXT|InputType.TYPE_TEXT_VARIATION_PASSWORD); password.setSingleLine(true); password.setSaveEnabled(false); layout.addView(password);
        CheckBox show=new CheckBox(this); show.setText("パスワードを表示"); layout.addView(show);
        show.setOnCheckedChangeListener((b,checked)->{password.setTransformationMethod(checked?android.text.method.HideReturnsTransformationMethod.getInstance():android.text.method.PasswordTransformationMethod.getInstance());password.setSelection(password.length());});
        start=new Button(this); start.setText("バックグラウンド接続 ON"); layout.addView(start);
        stop=new Button(this); stop.setText("接続 OFF"); layout.addView(stop);
        status=new TextView(this); status.setTextSize(17); layout.addView(status);
        Button web=new Button(this); web.setText("XWAV設定を開く"); layout.addView(web);
        web.setOnClickListener(v->startActivity(new Intent(Intent.ACTION_VIEW,Uri.parse("https://hnashisei-droid.github.io/xwav/"))));
        start.setOnClickListener(v->{
            if(SyncService.running)return;
            if(email.getText().toString().trim().isEmpty()||password.length()==0){SyncService.status="メールアドレスとパスワードを入力してください";status.setText(SyncService.status);return;}
            if(Build.VERSION.SDK_INT>=33 && checkSelfPermission(Manifest.permission.POST_NOTIFICATIONS)!=PackageManager.PERMISSION_GRANTED){
                requestPermissions(new String[]{Manifest.permission.POST_NOTIFICATIONS}, 9); return;
            }
            begin();
        });
        stop.setOnClickListener(v->stopService(new Intent(this,SyncService.class)));
    }
    private void begin(){
        Intent i=new Intent(this,SyncService.class);
        i.putExtra("email",email.getText().toString().trim()); i.putExtra("password",password.getText().toString());
        try{startForegroundService(i); password.setText(""); start.setEnabled(false);}
        catch(RuntimeException e){status.setText("接続を開始できません。画面を開いた状態で再試行してください。");}
    }
    @Override public void onRequestPermissionsResult(int request,String[] permissions,int[] results){
        super.onRequestPermissionsResult(request,permissions,results);
        if(request==9&&results.length>0&&results[0]==PackageManager.PERMISSION_GRANTED&&password.length()>0)begin();
        else if(request==9)Toast.makeText(this,"通知を許可してから接続してください",Toast.LENGTH_LONG).show();
    }
    @Override protected void onResume(){super.onResume();handler.post(refresh);}
    @Override protected void onPause(){handler.removeCallbacks(refresh);super.onPause();}
}
