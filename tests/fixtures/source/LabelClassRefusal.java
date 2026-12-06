final class LabelClassRefusal implements java.io.Serializable {
    private String caption = "red";
    private String tint = "blue";
    private void writeObject(java.io.ObjectOutputStream output) throws java.io.IOException {
        throw new java.io.NotSerializableException();
    }
    public int edition() { return 1; }
}
