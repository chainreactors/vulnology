public class PalettePreview {
    private final int[] tones = new int[]{2};
    private int[] spare = new int[]{3};
    public int[] display() {
        return this.tones.clone();
    }
}
