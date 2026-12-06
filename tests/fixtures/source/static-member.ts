class Counter {
  static value = 0;
  static readonly limit = 2;
  local!: number;
}
class Label {
  static value = 0;
}
class Builder {
  first!: Counter;
  second!: Counter;
  make() {
    this.first = new Counter();
    this.second = new Counter();
  }
  other() { new Label(); }
}
