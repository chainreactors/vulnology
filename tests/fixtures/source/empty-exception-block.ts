function empty() {
  try { throw "failed"; } catch (error) { /* pending handling */ }
}

function semicolonOnly() {
  try { throw "failed"; } catch { ; }
}

function handles() {
  try { throw "failed"; } catch (error) { return "caught"; }
}

function absent() {
  const text = "catch (error) {}";
  return text;
}

function nestedCallable() {
  function child() {
    try { throw "child"; } catch {}
  }
  return child;
}

function nestedHandler() {
  try { throw "outer"; } catch {
    try { throw "inner"; } catch {}
  }
}
