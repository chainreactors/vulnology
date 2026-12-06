final class AlternateMonitor {
    int named() { synchronized ("blue") { return 1; } }
}
