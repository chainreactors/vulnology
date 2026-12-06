@SuppressWarnings({"deprecation", "removal"})
class ReviewPage implements Cloneable {
    @Override public ReviewPage clone() throws CloneNotSupportedException {
        return (ReviewPage) super.clone();
    }

    ReviewPage clone(int number) {
        return new ReviewPage();
    }

    @Override protected void finalize() throws Throwable {
        super.finalize();
    }

    void finalize(int revision) {}

    void closePreview(ReviewPage other) throws Throwable {
        other.finalize();
    }

    void markPreview() {
        finalize(1);
    }

    Runnable schedulePreview() {
        return () -> {
            try { finalize(); } catch (Throwable error) { throw new IllegalStateException(error); }
        };
    }
}

class AliasPage extends ReviewPage {
    @Override public AliasPage clone() throws CloneNotSupportedException {
        AliasPage copy = (AliasPage) super.clone();
        AliasPage result = copy;
        return result;
    }
}

class RevisedPage extends ReviewPage {
    @Override public RevisedPage clone() throws CloneNotSupportedException {
        RevisedPage copy = (RevisedPage) super.clone();
        copy = new RevisedPage();
        return copy;
    }
}

class BlankPage extends ReviewPage {
    @Override public BlankPage clone() throws CloneNotSupportedException {
        super.clone();
        return new BlankPage();
    }
}
