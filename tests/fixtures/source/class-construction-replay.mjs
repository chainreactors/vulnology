import assert from "node:assert/strict";
import { evaluateFixture } from "./typescript-replay.mjs";

const [compiler] = process.argv.slice(2);
assert.equal(evaluateFixture(compiler, "ES2022", `(() => {
  const values = [Assembly.saved, Assembly.cached, Assembly.build(), new Assembly().field];
  return values.every((value) => value instanceof Item) && new Set(values).size === values.length;
})()`), true);
