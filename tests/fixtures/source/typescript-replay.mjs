import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { createContext, runInContext } from "node:vm";

export function runTypeScript(compiler, source, target) {
  const ts = createRequire(import.meta.url)(compiler);
  assert.ok(Object.hasOwn(ts.ScriptTarget, target), `unknown TypeScript target ${target}`);
  const emitted = ts.transpileModule(source, {
    reportDiagnostics: true, compilerOptions: { target: ts.ScriptTarget[target], module: ts.ModuleKind.ES2020 },
  });
  assert.deepEqual(emitted.diagnostics, []);
  const context = createContext({});
  runInContext(emitted.outputText, context, { timeout: 1000 });
  return context;
}

export function evaluateFixture(compiler, target, expression) {
  const context = runTypeScript(compiler, readFileSync("probe.ts", "utf8"), target);
  return runInContext(expression, context, { timeout: 1000 });
}
