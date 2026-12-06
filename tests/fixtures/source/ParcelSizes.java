final class ParcelSizes {
    static int recovered(byte[] packet) {
        try {
            return packet.length;
        } catch (java.lang.NullPointerException missing) {
            return -1;
        }
    }

    static int checked(byte[] packet) {
        if (packet == null) return -1;
        try {
            return packet.length;
        } catch (java.lang.NullPointerException missing) {
            return -1;
        }
    }

    static int otherGuard(byte[] header, byte[] packet) {
        if (null == header) return -1;
        try {
            return packet.length;
        } catch (java.lang.NullPointerException missing) {
            return -1;
        }
    }

    static int shadowed(byte[] packet) {
        try {
            return packet.length;
        } catch (NullPointerException unrelated) {
            return -1;
        }
    }

    static int explicit(byte[] packet) {
        if (packet == null) return -1;
        return packet.length;
    }

    static int general(byte[] packet) {
        try {
            return packet.length;
        } catch (RuntimeException error) {
            return -1;
        }
    }

    static final class NullPointerException extends RuntimeException {}
}
