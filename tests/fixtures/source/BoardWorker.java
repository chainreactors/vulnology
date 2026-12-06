final class BoardWorker {
    static void start(int page) { }

    static String schedule(Thread worker, Runnable update, int priority) {
        worker.setPriority(priority);
        worker.start();
        update.run();
        start(priority);
        return worker.getName();
    }
}
