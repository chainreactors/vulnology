import { pathToFileURL } from "node:url";

const { applyPalette } = await import(pathToFileURL(process.argv[2]));
const samples = [
  ["shadow", [["tone", "blue"]]],
  ["two", [["tone", "blue"], ["label", "sky"]]],
  ["filtered", [["note", "draft"]]],
  ["repeated", [["tone", "blue"], ["tone", "green"]]],
];

const trials = samples.map(([name, fields]) => {
  const template = Object.freeze(Object.assign(Object.create(null), { tone: "gray", label: "sample" }));
  const before = Object.entries(template);
  const item = applyPalette(template, fields);
  const protectedBase = Object.values(Object.getOwnPropertyDescriptors(template))
    .every(d => Object.hasOwn(d, "value") && !d.configurable && !d.writable);
  return { name, fields, before, after: Object.entries(template), own: Object.entries(item),
    distinct: item !== template, immediate: Object.getPrototypeOf(item) === template,
    root: Object.getPrototypeOf(template) === null, frozen: Object.isFrozen(template), protectedBase };
});

process.stdout.write(JSON.stringify({ node: process.version, trials }));
