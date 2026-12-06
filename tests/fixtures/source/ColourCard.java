package sample;

public final class ColourCard {
    private int shade = 2;

    private final class Slip {
        private int stamp = 3;

        int colour() { return shade; }
    }

    private static final class Fixed {
        private int stamp = 4;
    }
}
