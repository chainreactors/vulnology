function Charge(paid: boolean, quote: number): number {
  const subtotal = quote;
  const due = quote;
  if (paid) {
    return subtotal + due;
  }
  return due;
}
