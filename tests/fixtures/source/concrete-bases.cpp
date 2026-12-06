// é shifts the named declaration offsets.
struct First {};
struct Second {};
struct Abstract { virtual void run() = 0; };
struct Mixed : public First, private Second, virtual Abstract {};
struct One : public First, Abstract {};
struct Derived : Mixed { void run() override {} };
