# Adds what the foreground-service plugin needs: Bluetooth "connected device" service type + small notification icon.
import re, shutil, os, sys
root = sys.argv[1]
mf = os.path.join(root, 'app/src/main/AndroidManifest.xml')
s = open(mf).read()
perms = ['android.permission.FOREGROUND_SERVICE', 'android.permission.FOREGROUND_SERVICE_CONNECTED_DEVICE', 'android.permission.WAKE_LOCK']
for p in perms:
    if p not in s:
        s = s.replace('</manifest>', f'    <uses-permission android:name="{p}" />\n</manifest>')
svc = ('        <receiver android:name="io.capawesome.capacitorjs.plugins.foregroundservice.NotificationActionBroadcastReceiver" />\n'
       '        <service android:name="io.capawesome.capacitorjs.plugins.foregroundservice.AndroidForegroundService" android:foregroundServiceType="connectedDevice" />\n')
if 'AndroidForegroundService' not in s:
    s = s.replace('</application>', svc + '    </application>')
open(mf, 'w').write(s)
d = os.path.join(root, 'app/src/main/res/drawable'); os.makedirs(d, exist_ok=True)
shutil.copy(os.path.join(os.path.dirname(__file__), 'ic_stat_bw.xml'), d)
print(s)
