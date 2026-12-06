package sample;

import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;
import javax.management.DescriptorKey;
import javax.management.MBeanOperationInfo;

public final class CardDesk {
    @Retention(RetentionPolicy.RUNTIME)
    public @interface Admission {
        @DescriptorKey("card.audience") String value();
    }

    public interface Broad {
        @Admission("reader editor") int preview();
        @Admission("reader editor") void clearCard();
    }

    public interface Limited {
        @Admission("reader editor") int preview();
        @Admission("editor") void clearCard();
    }

    public interface Preview {
        @Admission("reader editor") int preview();
    }

    public static final class Board implements Broad, Limited, Preview {
        private int marker = 7;
        public int preview() { return marker; }
        public void clearCard() { marker = 0; }
        public void localClear() { marker = 0; }
    }

    public static boolean admits(MBeanOperationInfo operation, String actor) {
        if (!actor.equals("reader") && !actor.equals("editor")) throw new IllegalArgumentException("unknown actor");
        Object value = operation.getDescriptor().getFieldValue("card.audience");
        if ("reader editor".equals(value)) return true;
        if ("editor".equals(value)) return actor.equals("editor");
        throw new IllegalArgumentException("unknown admission descriptor");
    }
}
