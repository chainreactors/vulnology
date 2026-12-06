final class LabelClassOverload implements java.io.Serializable {
    private String caption = "red";
    private String tint = "blue";
    private void writeObject() {}
    public int edition() { return 1; }
}
