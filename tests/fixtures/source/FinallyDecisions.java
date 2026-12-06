import java.util.function.IntSupplier;

final class FinallyDecisions {
    static int choose(boolean first) {
        try {
            return 1;
        } catch (RuntimeException problem) {
            return 2;
        } /* finally in trivia */ finally /* } */ {
            if (first) return 3;
        }
    }

    static int nestedOnly() {
        try {
            return 1;
        } finally {
            IntSupplier later = () -> { return 2; };
            class Local { int value() { return later.getAsInt(); } }
            new Local().value();
        }
    }

    static int nestedBlocks() {
        try {
            try { return 1; } finally { return 2; }
        } finally {
            try { return 3; } finally { return 4; }
        }
    }
}
