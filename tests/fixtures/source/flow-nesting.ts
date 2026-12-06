// Unicode before the evidence sites: é
export function measure(a: boolean) {
  if (a) {
    while (a) {
      return a ? 1 : 2;
    }
  }
  if (a) {
    const nested = () => {
      if (a) while (a) if (a) return 3;
      return 0;
    };
    return nested();
  }
  return 0;
}
