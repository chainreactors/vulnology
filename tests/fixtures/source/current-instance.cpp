struct Token { ~Token() = default; };

struct Session {
  void finish() { this->~Session(); }
};

struct Lease {
  void finish() { delete this; }
};

struct Envelope {
  Token part;
  void finish() { part.~Token(); }
};
