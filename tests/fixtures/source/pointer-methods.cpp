struct RawSlot {
  int *value;
};

struct ConfiguredSlot {
  int *value;
  explicit ConfiguredSlot(int *input) : value(input) {}
};

struct SharedSlot {
  int *value;
  SharedSlot(const SharedSlot &) = default;
};

struct AssignedSlot {
  int *value;
  AssignedSlot &operator=(const AssignedSlot &) = default;
};

struct PartialCopy {
  int *first;
  int *second;
  PartialCopy(const PartialCopy &other) : first(other.first) {}
};

struct Scalar {
  int value;
};
