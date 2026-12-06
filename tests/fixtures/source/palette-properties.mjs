export function applyPalette(template, fields) {
  const item = Object.create(template);
  for (const [field, value] of fields) {
    if (field === "tone" || field === "label") {
      Object.defineProperty(item, field, { value, enumerable: true, configurable: true });
    }
  }
  return item;
}
