@SuppressWarnings({"deprecation", "removal"})
class ReadingCard {
    @Override protected void finalize() throws Throwable {
        try { toString(); } finally { super /* ancestor */ .finalize(); }
    }
    public void finalize(int edition) {}
}

class PublicCard extends ReadingCard {
    @Override public void finalize() {}
}

class MirrorCard extends ReadingCard {
    ReadingCard peer;
    @Override protected void finalize() throws Throwable { peer.finalize(); }
}

class NumberedCard extends ReadingCard {
    @Override public void finalize() { super.finalize(1); }
}

class DeferredCard extends ReadingCard {
    @Override public void finalize() {
        Runnable later = () -> {
            try { super.finalize(); } catch (Throwable ignored) { }
        };
    }
}
