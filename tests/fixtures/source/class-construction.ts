// 初始化
class Item {}
class Other {}
class Assembly {
  static saved: Item;
  static {
    this.saved = new Item();
    const spare = new Other();
  }
  static {}
  static { new Other(); }
  static cached = new Item();
  field = new Item();
  static build() { return new Item(); }
  constructor() { new Other(); }
}
