class Mark;
void record(const Mark*, char);

class Mark final {
public:
    Mark() { record(this, 'C'); }
    Mark(const Mark&) = delete;
    Mark& operator=(const Mark&) = delete;
    void read() const { record(this, 'R'); }
    ~Mark() { record(this, 'D'); }
};

struct Shelf {
    static void visit(const Mark& incoming, bool readIncoming) {
        Mark local;
        if (readIncoming) incoming.read();
        local.read();
    }
};
