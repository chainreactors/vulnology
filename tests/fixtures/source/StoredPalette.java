final class Pigment {}
final class Label implements java.io.Serializable {}

final class StoredPalette implements java.io.Serializable {
    final Label label = new Label();
    final Pigment accent = new Pigment();
}

final class DraftPalette implements java.io.Serializable {
    final transient Pigment preview = new Pigment();
    final Label label = new Label();
    static final Pigment example = new Pigment();
}

final class EmptyPalette implements java.io.Serializable {
    final Pigment accent = null;
}

final class LocalPalette {
    final Pigment accent = new Pigment();
}
