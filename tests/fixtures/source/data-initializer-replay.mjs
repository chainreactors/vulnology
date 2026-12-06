import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { runTypeScript } from "./typescript-replay.mjs";

const [compiler] = process.argv.slice(2);
const supplied = JSON.parse(readFileSync("configuration.json", "utf8"));
assert.equal(supplied.length, 2);
assert.notEqual(supplied[0][0], supplied[1][0]);
assert.notEqual(supplied[0][1], supplied[1][1]);
const api = runTypeScript(compiler, readFileSync("probe.ts", "utf8"), "ES2022");
const hosts = [api.Direct(), api.Named(), api.Configured("fixed.example")];
for (const [environment, value] of supplied) {
  assert.equal(api.Named(), "relay.example", environment);
  hosts.push(api.Configured(value));
}
const port = api.Port();
const label = "Relay: " + api.Direct();
const expected = ["relay.example", "relay.example", "fixed.example", ...supplied.map(([, value]) => value)];
assert.equal(hosts.length, expected.length);
hosts.forEach((host, i) => {
  const address = new URL(`http://${host}:${port}`);
  assert.equal(address.hostname, expected[i]);
  assert.equal(address.port, "443");
});
assert.equal(label, "Relay: relay.example");
assert.equal(api.Enabled(), true);
