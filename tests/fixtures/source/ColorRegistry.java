package sample;

import java.lang.reflect.Constructor;
import java.util.Map;
import java.util.function.Consumer;

public final class ColorRegistry {
    public interface Tone {
        String display();
    }

    public record Sky() implements Tone {
        public String display() { return "blue"; }
    }

    public record Leaf() implements Tone {
        public String display() { return "green"; }
    }

    private static final Map<String, Class<? extends Tone>> TYPES =
            Map.of("sky", Sky.class, "leaf", Leaf.class);

    public static void select(String input, boolean fixed, boolean construct, boolean display,
                              Consumer<Constructor<?>> selected, Consumer<Tone> created,
                              Consumer<String> output) throws ReflectiveOperationException {
        String key = fixed ? "sky" : input;
        Class<? extends Tone> type = TYPES.get(key);
        if (type == null) return;
        Constructor<? extends Tone> constructor = type.getDeclaredConstructor();
        selected.accept(constructor);
        if (!construct) return;
        Tone tone = constructor.newInstance();
        created.accept(tone);
        if (display) output.accept(tone.display());
    }
}
