import assert from "node:assert/strict";
import { evaluateFixture } from "./typescript-replay.mjs";

const [compiler] = process.argv.slice(2);
assert.equal(evaluateFixture(compiler, "ES2022", `(() => {
  const factory = new Builder();
  factory.make();
  Counter.value = 7;
  return factory.first instanceof Counter && factory.second instanceof Counter &&
    factory.first !== factory.second && Counter.value === 7 && Label.value === 0;
})()`), true);
