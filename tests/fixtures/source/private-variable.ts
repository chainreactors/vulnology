class Vault {
  private total = 0;
  public count = 0;
  read() { return this.total; }
  public clear() { this.total = 0; }
  private peek() { return this.total; }
  value() { return this.count; }
  relay() { return this.peek(); }
}
class Other {
  private total = 0;
  read() { return this.total; }
}
