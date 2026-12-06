function Sink(from: number, to: number, enabled: boolean): void {}

// 保留原始 UTF-8 字节位置。
function Forward(source: number, destination: number, enabled: boolean): void {
  Sink(source, destination, enabled);
}

function Literal(): void {
  Sink(0, 7, true);
}

function Repeated(source: number): void {
  Sink(source, source, false);
}

function Recursive(value: number): void {
  Recursive(value);
}
