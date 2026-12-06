export interface InputRecord {
  declaredLength: bigint;
  values: readonly bigint[];
}

export function validatesLength(input: InputRecord): boolean {
  return input.declaredLength >= 0n;
}
