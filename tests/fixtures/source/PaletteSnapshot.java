public class PaletteSnapshot {
    private int[] tones = new int[]{2};
    private int[] spare = new int[]{3};
    public void accept(int[] given) {
        this.tones = given.clone();
    }
}
