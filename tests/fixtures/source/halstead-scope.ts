// é precedes the measured body.
function score(v: number) {
  v = v + 1;
  return v + 1; // identifier and operator repetitions
}

function literals(s: string) {
  return `é${s}` + /a+/u.source;
}
