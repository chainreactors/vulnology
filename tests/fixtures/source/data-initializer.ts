// 同一名称可绑定到常量或入参。
const relay = "relay.example";

function Direct(): string {
  let endpoint = "relay.example";
  return endpoint;
}

function Named(): string {
  const endpoint = relay;
  return endpoint;
}

function Configured(relay: string): string {
  const endpoint = relay;
  return endpoint;
}

function Port(): number {
  const port = 443;
  return port;
}

function Enabled(): boolean {
  let enabled = true;
  return enabled;
}
