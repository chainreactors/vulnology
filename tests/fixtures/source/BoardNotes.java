class BoardNotes {
    int notes;
    void comments() { synchronized (this) { /* note ; */ } }
    void semis() { synchronized (this) { ; // no update
        ; } }
    void filled() { synchronized (this) { notes++; } }
    void ordinary() { {} }
    synchronized void modifier() {}
    void outside() {
        class Local { void mark() { synchronized (this) {} } }
        Runnable later = () -> { synchronized (this) {} };
    }
    void nested() { synchronized (this) { synchronized (this) { ; } } }
    static class Label { void mark() { synchronized (this) {} } }
}
