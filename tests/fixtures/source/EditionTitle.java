public final class EditionTitle {
    static String title(String text) {
        return text.strip();
    }

    static String caption(String text) {
        return text.trim();
    }

    public static void main(String[] args) {
        System.out.println(Runtime.version().feature());
        System.out.println(title(args[0]));
        System.out.println(caption(args[0]));
    }
}
