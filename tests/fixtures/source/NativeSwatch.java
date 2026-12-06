package sample;

public final class NativeSwatch {
    private static native int colour();
    private static native int unused();

    public static int select(boolean useNative) {
        return useNative ? colour() : 7;
    }
}
