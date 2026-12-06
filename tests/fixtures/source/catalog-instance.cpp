class Catalog final {
    inline static unsigned builds = 0;
    Catalog() { ++builds; }
    ~Catalog() {}

public:
    Catalog(const Catalog&) = delete;
    Catalog& operator=(const Catalog&) = delete;

    static Catalog& instance() {
        static Catalog value;
        return value;
    }

    static unsigned constructions() { return builds; }
};
