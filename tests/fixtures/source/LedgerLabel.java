package museum.records;

public class LedgerLabel {
    static int edition;
    public static int displayOrder;
}

class LabelIndex {
    static int current() { return LedgerLabel.edition; }
    static int order() { return LedgerLabel.displayOrder; }
}
