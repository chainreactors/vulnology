// é shifts the named declaration offsets.
struct Plain {};
struct HasChild : Plain { virtual void work() {} };
struct PlainLeaf : HasChild {};
struct VirtualRoot { virtual ~VirtualRoot() = default; };
struct Implicit : VirtualRoot {};
struct ImplicitLeaf : Implicit {};
struct Declares : Implicit { ~Declares() override = default; };
struct Isolated { virtual void work() {} };
