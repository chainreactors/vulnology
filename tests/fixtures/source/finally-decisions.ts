export function choose(first: boolean) {
  try {
    return "α";
  } catch {
    return "β";
  } /* finally in trivia */ finally /* } */ {
    if (first) return "γ";
  }
}

export function nestedOnly() {
  try {
    return "return";
  } finally {
    const later = () => { return "finally"; };
    class Local { value() { return later(); } }
    new Local().value();
  }
}

export function nestedBlocks() {
  try {
    try { return 1; } finally { return 2; }
  } finally {
    try { return 3; } finally { return 4; }
  }
}
