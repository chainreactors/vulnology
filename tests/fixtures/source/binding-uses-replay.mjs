import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { runTypeScript } from "./typescript-replay.mjs";

const api = runTypeScript(process.argv[2], readFileSync("probe.ts", "utf8"), "ES2022");
for (const [goods, freight, retail, member] of [[14, 7, 21, 12], [20, 3, 23, 18]]) {
  assert.equal(api.Receipt(goods, freight, false), retail);
  assert.equal(api.Receipt(goods, freight, true), member);
  assert.equal(api.Separate(goods, freight), goods);
  assert.equal(api.Separate(goods, -freight), -freight);
  assert.equal(api.Defaulted(freight), freight);
}
