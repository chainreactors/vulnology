"""Check registered Vulnology proofs with the pinned standalone Lean compiler."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
PROFILE = ROOT / "profiles" / "cwe"
SMOKE_CASES = (
    "missing-without-exploit",
    "public-resource",
    "public-resource-overclaim",
    "285-fail-closed-boundary",
    "fail-closed-overclaim",
    "numeric-underflow-not-overflow",
    "numeric-underflow-overflow-overclaim",
    "null-pointer-checked-caller-performs-check-and-prevents-dereference",
    "null-pointer-checked-caller-dereferences-null-overclaim",
    "reference-count-missing-update-has-resource-control-failure",
    "reference-count-exact-update-is-safe",
)


def theory(modules, roots):
    sources = {}
    active = set()
    complete = set()

    def visit(name):
        if name in complete:
            return
        if name in active:
            raise ValueError(f"cyclic Lean module dependency at {name}")
        active.add(name)
        module = modules[name]
        for dependency in module.get("requires", []):
            visit(dependency)
        for source in module["sources"]:
            path = (PROFILE / source).resolve(strict=True)
            if not path.is_relative_to(ROOT) or path.suffix != ".lean":
                raise ValueError(f"invalid Lean source: {source}")
            sources[path] = None
        active.remove(name)
        complete.add(name)

    for name in roots:
        visit(name)
    return "\n".join(path.read_text(encoding="utf-8") for path in sources)


def proof_mismatch(diagnostic, source, proof_lines):
    file = Path(diagnostic["fileName"])
    start = diagnostic["pos"]["line"]
    end = (diagnostic.get("endPos") or {}).get("line", start)
    if file not in (source, Path(source.name)) or start not in proof_lines:
        return False
    if end not in proof_lines or end < start:
        return False

    message = diagnostic["data"]
    if diagnostic["kind"] == "Tactic.unsolvedGoals":
        return message.startswith("unsolved goals\n")
    if diagnostic["kind"] != "[anonymous]":
        return False
    return (
        message.startswith((
            "tactic 'rfl' failed, the left-hand side",
            "type mismatch\n",
            "application type mismatch\n",
        ))
        or (message.startswith("type mismatch, term\n")
            and "\nafter simplification has type\n" in message
            and "\nbut is expected to have type\n" in message)
        or (message.startswith("tactic 'decide' proved that the proposition\n")
            and message.endswith("\nis false"))
    )


def check_case(case, modules, source, lean, env):
    model = theory(modules, case["modules"])
    prefix = f"import Lean\n\n{model}\n\nexample : (\n{case['goal']}\n) :=\n"
    proof = case["proof"].rstrip("\n") + "\n"
    proof_start = prefix.count("\n") + 1
    proof_lines = range(proof_start, proof_start + proof.count("\n"))
    source.write_text(prefix + proof, encoding="utf-8", newline="\n")
    result = subprocess.run(
        [lean, "--tstack=65536", "--json", str(source)],
        cwd=ROOT, env=env, capture_output=True, encoding="utf-8", timeout=60,
    )
    diagnostics = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    errors = [entry for entry in diagnostics if entry["severity"] == "error"]
    if any("uses 'sorry'" in entry["data"] for entry in diagnostics):
        raise ValueError("Lean reported an admitted proof")
    if result.stderr:
        raise ValueError(result.stderr.strip())
    if case.get("accepted", True):
        if result.returncode == 0 and not errors:
            return
        expectation = "expected Lean to accept the proof"
    else:
        if result.returncode == 1 and errors and all(
            proof_mismatch(entry, source, proof_lines) for entry in errors
        ):
            return
        expectation = "expected Lean to reject the submitted proof"
    messages = "\n".join(entry["data"] for entry in errors)
    raise ValueError(f"{expectation} (Lean exit {result.returncode})\n{messages}".rstrip())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", help="case names, or the smoke suite when omitted")
    parser.add_argument("--all", action="store_true", help="check every registered proof and rejection")
    parser.add_argument("--lean", type=Path, help="path to Lean when it is outside PATH")
    args = parser.parse_args()
    if args.all and args.cases:
        parser.error("choose --all or name individual cases")

    profile = json.loads((PROFILE / "profile.json").read_bytes())
    proofs = json.loads((PROFILE / profile["cases"]).read_bytes())
    rejection_path = ROOT / "tests" / "rejections.json"
    rejections = json.loads(rejection_path.read_bytes())
    cases = {case["name"]: case for case in proofs + rejections}
    names = list(cases) if args.all else args.cases or SMOKE_CASES
    for name in names:
        if name not in cases:
            parser.error(f"unknown case: {name}")

    lean = str(args.lean.absolute()) if args.lean else "lean"
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    version = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    try:
        result = subprocess.run(
            [lean, "--version"], cwd=ROOT, env=env, capture_output=True,
            encoding="utf-8", timeout=60,
        )
    except (OSError, subprocess.TimeoutExpired) as error:
        parser.error(str(error))
    if result.returncode or f"version {version}," not in result.stdout:
        parser.error(f"expected Lean {version}. {result.stdout.strip()} {result.stderr.strip()}")

    failures = 0
    with TemporaryDirectory(prefix="vulnology-tests-") as directory:
        source = Path(directory).resolve() / "Case.lean"
        for name in names:
            try:
                check_case(cases[name], profile["modules"], source, lean, env)
            except (KeyError, ValueError, OSError, subprocess.TimeoutExpired) as error:
                print(f"FAIL {name}: {error}", file=sys.stderr, flush=True)
                failures += 1
            else:
                print(f"PASS {name}", flush=True)
    print(f"{len(names) - failures}/{len(names)} cases passed")
    return int(failures > 0)


if __name__ == "__main__":
    sys.exit(main())
