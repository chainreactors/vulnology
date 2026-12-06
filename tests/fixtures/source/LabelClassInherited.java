class LabelBase implements java.lang.Cloneable, java.io.Serializable {}
final class LabelClassInherited extends LabelBase {
    private String caption = "red";
    private transient String tint = "blue";
    public int edition() { return 1; }
}
