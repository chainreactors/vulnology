package sample;

import java.io.IOException;
import java.io.PrintWriter;
import javax.servlet.GenericServlet;
import javax.servlet.RequestDispatcher;
import javax.servlet.ServletRequest;
import javax.servlet.ServletResponse;

public final class CardNotice extends GenericServlet {
    public static final class CardFailure extends RuntimeException {
        CardFailure() { super("SAMPLE_CARD_DETAIL", null, false, false); }
    }

    private static void work(boolean handled) {
        try {
            throw new CardFailure();
        } catch (CardFailure fault) {
            if (!handled) throw fault;
        }
    }

    public static void publish(Throwable error, PrintWriter output) {
        output.println("Unhandled sample error: " + error.getMessage());
        output.flush();
    }

    public static void main(String[] args) {
        work(Boolean.parseBoolean(args[0]));
    }

    @Override
    public void service(ServletRequest request, ServletResponse response) throws IOException {
        Throwable error = (Throwable) request.getAttribute(RequestDispatcher.ERROR_EXCEPTION);
        if (error != null) {
            publish(error, response.getWriter());
            return;
        }
        work(Boolean.TRUE.equals(request.getAttribute("sample.handled")));
    }
}
