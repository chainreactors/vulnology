package sample;

import java.io.Serializable;
import javax.servlet.http.HttpSession;

public final class SessionPalette {
    public static final String SLOT = "swatch";

    public static final class Card implements Serializable {
        private static final long serialVersionUID = 1L;
        public final Object member;
        Card(Object member) { this.member = member; }
    }

    public static Object value(String name) {
        return switch (name) {
            case "label" -> "blue";
            case "plain" -> new Object();
            case "card" -> new Card("blue");
            case "opaqueCard" -> new Card(new Object());
            default -> throw new IllegalArgumentException("unknown sample");
        };
    }

    public static void bind(HttpSession session, Object value, boolean store) {
        if (store) session.setAttribute(SLOT, value);
    }
}
