function Receipt(goods: number, freight: number, member: boolean): number {
  let amount = goods;
  if (member) {
    amount = amount - 2;
  }
  const total = amount;
  amount = freight;
  if (member) {
    amount = 0;
  }
  return total + amount;
}

function Separate(goods: number, freight: number): number {
  const amount = goods;
  {
    const amount = freight;
    if (amount < 0) {
      return amount;
    }
  }
  return amount;
}

function Defaulted(freight: number): number {
  let amount: number;
  amount = freight;
  return amount;
}
