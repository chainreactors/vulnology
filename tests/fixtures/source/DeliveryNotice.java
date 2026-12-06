import java.io.EOFException;
import java.io.IOException;
import java.sql.SQLException;

final class DeliveryNotice {
    static void read(boolean empty) throws Exception {
        try {
            if (empty) throw new EOFException();
        } catch (Exception problem) {
            throw new Exception("missing notice", problem);
        }
    }

    static void refresh(boolean retry) throws IOException, SQLException {
        try {
            if (retry) throw new EOFException();
            throw new SQLException();
        } catch (IOException | SQLException detail) {
            throw detail;
        }
    }
}

final class OtherNotice {
    static final class Exception extends RuntimeException {}

    static void parse() {
        try {
            throw new Exception();
        } catch (Exception local) {
            Runnable deferred = () -> {
                try {
                    throw new IllegalArgumentException();
                } catch (RuntimeException separate) {
                    return;
                }
            };
        }
    }
}
