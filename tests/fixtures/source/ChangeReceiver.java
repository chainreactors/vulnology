package org.example.gallery;

import android.content.BroadcastReceiver;
import android.content.Context;
import android.content.Intent;
import android.os.Build;
import android.os.Process;

public final class ChangeReceiver extends BroadcastReceiver {
    private static final String ACTION = "org.example.gallery.CHANGED";
    private boolean accepted;

    static boolean accepts(int senderUid, int ownUid, String action) {
        return ownUid >= 0 && senderUid == ownUid && ACTION.equals(action);
    }

    @Override
    public void onReceive(Context context, Intent intent) {
        accepted = Build.VERSION.SDK_INT >= 34 && intent != null
                && accepts(getSentFromUid(), Process.myUid(), intent.getAction());
    }

    static Intent prepare(Context context, String label) {
        return new Intent(context, ChangeReceiver.class).setAction(ACTION).putExtra("label", label);
    }
}
