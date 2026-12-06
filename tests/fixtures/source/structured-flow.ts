// é shifts source byte offsets.
function score(a: boolean, b: boolean) {
  while (a) {
    if (b) break;
    continue;
  }
  return 0;
}

function unsupported(a: boolean) {
  if (a) throw 0;
}
