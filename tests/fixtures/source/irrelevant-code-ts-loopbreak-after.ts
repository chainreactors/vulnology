// 字节坐标不能因为删除而移动。
function AfterReturn(value: number): number {
  return value;
  value++;
  return value;
}

function LoopBreak(value: number): number {
  while (value > 0) {
    break;
                      
  }
  return value;
}

function Branches(flag: boolean, value: number): number {
  if (flag) { return value; } else { return 0; }
  value =
    value + 1;
  return value;
}

function Live(flag: boolean, value: number): number {
  if (flag) { return value; }
  value++;
  return value;
}

function Declaration(value: number): number {
  return value;
  let inner = 1;
  return inner;
}
