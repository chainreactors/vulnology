export function format<T>(this: object, { prefix }: { prefix: string }, value: T, suffix = "", ...rest: T[]) {
  return prefix + suffix;
}
