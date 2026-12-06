import java.io.PrintStream;
import java.net.URL;
import java.net.URLClassLoader;

final class LoaderCatalogue {
    static String newInstance(int edition) { return "edition"; }

    static void inspect(Thread thread, URL[] locations, ClassLoader context, PrintStream output) {
        URLClassLoader.newInstance(locations);
        thread.getContextClassLoader();
        thread.setContextClassLoader(context);
        thread.getName();
        System.setOut(output);
        newInstance(1);
    }
}
