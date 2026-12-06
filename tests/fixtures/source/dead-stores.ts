// 声明身份与 UTF-8 字节位置。
function Overwritten(flag: boolean): number {
  let value = 1;
  if (flag) { value = 2; } else { value = 3; }
  return value;
}

function ReadOnOneBranch(flag: boolean): number {
  let value = 1;
  if (flag) { return value; }
  value = 2;
  return value;
}

function SelfRead(): number {
  let value = 1;
  value = value + 1;
  return value;
}

function Shadow(): number {
  let value = 1;
  { let value = 2; if (value < 0) { return value; } }
  value = 3;
  return value;
}

function LoopKilled(flag: boolean): number {
  let value = 1;
  while (flag) { value = 2; flag = false; }
  value = 3;
  return value;
}

function LoopReads(): number {
  let value = 0;
  while (value < 2) { value++; }
  return value;
}

function ScopeExit(): number {
  let value = 1;
  if (value < 0) { return value; }
  value = 2;
  return 0;
}
