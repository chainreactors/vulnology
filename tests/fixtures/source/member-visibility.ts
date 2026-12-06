class Ledger {
  public /* declaration */ readonly token: number = 1;
  protected balance: number = 2;
  private note: number = 3;
  #nonce: number = 4;
  count: number = 5;
  public static count: number = 6;
  constructor(readonly region: number, private readonly slot: number) {}
  public summary(): number { return this.count; }
}

class Mirror {
  private token: number = 7;
}
