final class CounterValue {
    static Integer store(int count) { return count; }
    static int load(Integer stored) { return stored; }
    static long copy(long count) {
        Long temporary = count;
        return temporary;
    }
    static long direct(long count) { return count; }
    static Double keep(Double count) { return count; }
}
