final class PaletteMonitors {
    int shared() { synchronized (PaletteMonitors.class) { return 1; } }
    int local() { synchronized (this) { return 1; } }
    int direct() { return 1; }
    static synchronized int groupMethod() { return 1; }
    synchronized int localMethod() { return 1; }
}
