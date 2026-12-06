import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { runTypeScript } from "./typescript-replay.mjs";

const [compiler] = process.argv.slice(2);
const context = runTypeScript(compiler, readFileSync("probe.ts", "utf8"), "ES2020");
for (const row of JSON.parse(readFileSync("observations.json", "utf8"))) {
  assert.ok(row.nativeUnits.every((n) => Number.isInteger(n) && n >= 0 && n <= 0xffff));
  const actual = String.fromCharCode(...row.nativeUnits);
  assert.equal(actual, row.text);
  assert.equal(context.Probe("different parameter", actual), row.returnedLength);
}
