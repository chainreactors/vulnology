import java.text.AttributedCharacterIterator;
import java.text.MessageFormat;
import java.util.Locale;

public final class EditionWording {
    public static final String PATTERN = "Edition {0}";

    public static String expression(String label) {
        String quoted = label.replace("\\", "\\\\").replace("'", "\\'");
        return "$" + "{'" + quoted + "'}";
    }

    public static AttributedCharacterIterator caption(String label) {
        MessageFormat template = new MessageFormat(PATTERN, Locale.ROOT);
        return template.formatToCharacterIterator(new Object[] { label });
    }
}
