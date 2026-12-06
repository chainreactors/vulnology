final class DisplayLifecycle {
    static final class Display {
        void exit(int page) { }
    }

    static void finish(boolean closeProcess, Display display, int page) {
        if (closeProcess) {
            java.lang.System.exit(0);
        } else {
            display.exit(page);
        }
    }
}
