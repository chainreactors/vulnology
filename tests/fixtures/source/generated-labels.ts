export function remaining(label: { first: string; second: string }) {
  const { first, ...rest } = label;
  return rest.second;
}
