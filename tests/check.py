"""Check registered Vulnology proofs and source-bound cases with Lean 4.19.0."""

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
CWE = ROOT / "vulnlib" / "cwe"
THEORIES = ROOT / "vulnlib" / "theories"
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
    "mapped-lookup-source",
    "mapped-mutated-source-overclaim",
    "mapped-address-binding-wildcard",
    "mapped-address-binding-wildcard-reject",
    "mapped-loop-platform-body-direct",
    "mapped-loop-platform-body-direct-reject",
)

IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*\Z")
DIGEST = re.compile(r"[0-9a-f]{64}\Z")


def sha256(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


PRECOMPILED_THEORIES = {
    (THEORIES / "material.lean").resolve(),
    (THEORIES / "provenance.lean").resolve(),
}


def build_support_oleans(olean_root: Path, lean: str, base_env: dict) -> dict:
    """Compile CWE.Material and CWE.Provenance once into .olean files and return updated env."""
    libdir = subprocess.run(
        [lean, "--print-libdir"], cwd=ROOT, env=base_env,
        capture_output=True, encoding="utf-8", timeout=60, check=True,
    ).stdout.strip()
    cwe_pkg = olean_root / "CWE"
    cwe_pkg.mkdir(parents=True, exist_ok=True)
    for src_name, mod_name in (("material.lean", "Material"), ("provenance.lean", "Provenance")):
        body = (THEORIES / src_name).read_text(encoding="utf-8")
        src_file = cwe_pkg / f"{mod_name}.lean"
        olean_file = cwe_pkg / f"{mod_name}.olean"
        src_file.write_text(f"import Lean\n\n{body}", encoding="utf-8", newline="\n")
        res = subprocess.run(
            [lean, "-R", str(olean_root), "-o", str(olean_file), str(src_file)],
            cwd=ROOT, env=base_env, capture_output=True, encoding="utf-8", timeout=120,
        )
        if res.returncode != 0:
            raise RuntimeError(f"failed to compile CWE.{mod_name}: {res.stdout}\n{res.stderr}".strip())
    env = base_env.copy()
    env["LEAN_PATH"] = f"{olean_root}{os.pathsep}{libdir}"
    return env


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
            path = (CWE / source).resolve(strict=True)
            if not path.is_relative_to(ROOT) or path.suffix != ".lean":
                raise ValueError(f"invalid Lean source: {source}")
            if path not in PRECOMPILED_THEORIES:
                sources[path] = None
        active.remove(name)
        complete.add(name)

    for name in roots:
        visit(name)
    return "\n".join(path.read_text(encoding="utf-8") for path in sources)


def checked_file(root: Path, descriptor: dict) -> bytes:
    path = descriptor["path"]
    relative = PurePosixPath(path)
    if relative.is_absolute() or ".." in relative.parts or "\\" in path or ":" in path:
        raise ValueError(f"source path escapes root: {path}")
    resolved = (root / path).resolve(strict=True)
    if not resolved.is_relative_to(root) or not resolved.is_file():
        raise ValueError(f"source path escapes root or is not a file: {path}")
    expected = descriptor["sha256"]
    if not isinstance(expected, str) or not DIGEST.fullmatch(expected):
        raise ValueError(f"invalid SHA-256 for {path}")
    raw = resolved.read_bytes()
    if sha256(raw) != expected:
        raise ValueError(f"source digest mismatch: {path}")
    return raw


def normalize_profile_module(profile_name: str) -> str:
    if profile_name.startswith("cwe/"):
        return profile_name[4:]
    return profile_name


def project_source_mapping(case: dict, modules: dict):
    """Assemble (model_text, goal, proof) for a migrated witness source-mapping case."""
    root = (CWE / case["root"]).resolve(strict=True)
    if not root.is_relative_to(ROOT):
        raise ValueError(f"source mapping root escapes repo: {case['root']}")
    mapping_path = (root / case["mapping"]).resolve(strict=True)
    proofs_path = (root / case["proofs"]).resolve(strict=True)
    if not mapping_path.is_relative_to(root) or not proofs_path.is_relative_to(root):
        raise ValueError(f"mapping/proofs path escapes root in {case['name']}")

    mapping = json.loads(mapping_path.read_bytes())
    candidates = json.loads(proofs_path.read_bytes())
    if mapping.get("format") != "witness-source-mapping/1":
        raise ValueError(f"unsupported source mapping format in {case['name']}")

    profile_roots = [
        normalize_profile_module(p) for p in mapping.get("profiles", [])
    ]
    libraries = theory(modules, profile_roots) if profile_roots else ""

    sources = {}
    for src in mapping["sources"]:
        sid = src["id"]
        if sid in sources:
            raise ValueError(f"duplicate source id: {sid}")
        sources[sid] = (src, checked_file(root, src))

    model_desc = mapping["model"]
    model_text = checked_file(root, model_desc).decode("utf-8")

    obligations = mapping["obligations"]
    obligation_names = {item["name"] for item in obligations}
    snippets = []
    annotations = {}
    referenced = set()

    for binding in mapping["bindings"]:
        symbol = binding["declaration"]
        if not IDENTIFIER.fullmatch(symbol) or symbol.startswith(("_witness_", "GroundedSource.")):
            raise ValueError(f"invalid declaration in binding: {symbol}")
        src_desc, raw = sources[binding["source"]]
        start, end = binding["start_byte"], binding["end_byte"]
        if not (0 <= start < end <= len(raw)):
            raise ValueError(f"invalid byte span {start}..{end} for {binding['source']}")
        snippet = raw[start:end]
        if sha256(snippet) != binding["sha256"]:
            raise ValueError(f"source fragment digest mismatch in {case['name']}")
        text = snippet.decode("utf-8")
        if binding["mode"] == "direct-lean" and (src_desc["path"], src_desc["sha256"]) != (
            model_desc["path"],
            model_desc["sha256"],
        ):
            raise ValueError("direct-lean source must match model bytes")
        referenced.update(binding["obligations"])
        ref = f"source:{src_desc['id']}@sha256:{src_desc['sha256']}:{start}-{end}"
        annotations.setdefault(symbol, []).append(ref)
        snippets.append(text)

    if referenced != obligation_names:
        raise ValueError(f"unbound obligations in {case['name']}")

    quote = lambda value: json.dumps(value, ensure_ascii=False)
    inputs = "\n".join(
        f"def snippet{idx} : String := {quote(text)}" for idx, text in enumerate(snippets)
    )
    attrs = "\n".join(
        f"attribute [source_ref {' '.join(map(quote, refs))}] {symbol}"
        for symbol, refs in annotations.items()
    )
    full_model = "\n".join(
        [libraries, "namespace GroundedSource", inputs, "end GroundedSource", model_text, attrs]
    )

    statements = [item["statement"] for item in obligations] + [mapping["claim"]]
    goal = "\n ∧ ".join(f"(\n{stmt}\n)" for stmt in statements)

    cand_obligations = candidates["obligations"]
    if set(cand_obligations) != obligation_names:
        raise ValueError(f"candidate obligations mismatch in {case['name']}")
    proof_terms = [cand_obligations[item["name"]] for item in obligations] + [candidates["claim"]]
    proof_lines = ["by"]
    for idx, (stmt, term) in enumerate(zip(statements, proof_terms)):
        proof_lines.append(f"  have obligation{idx} : (\n{stmt}\n) := (\n{term}\n)")
    assembled = f"obligation{len(statements) - 1}"
    for idx in reversed(range(len(statements) - 1)):
        assembled = f"And.intro obligation{idx} ({assembled})"
    proof_lines.append("  exact " + assembled)
    proof = "\n".join(proof_lines)
    return full_model, goal, proof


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
            "tactic 'rfl' failed, equality expected",
            "type mismatch\n",
            "application type mismatch\n",
            "tactic 'decide' failed for proposition",
            "failed to synthesize\n  Decidable",
        ))
        or (message.startswith("type mismatch, term\n")
            and "\nafter simplification has type\n" in message
            and "\nbut is expected to have type\n" in message)
        or (message.startswith("tactic 'decide' proved that the proposition\n")
            and message.endswith("\nis false"))
    )


def run_lean(source: Path, content: str, lean: str, env: dict):
    source.write_text(content, encoding="utf-8", newline="\n")
    result = subprocess.run(
        [lean, "--tstack=65536", "--json", str(source)],
        cwd=ROOT, env=env, capture_output=True, encoding="utf-8", timeout=120,
    )
    diagnostics = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    errors = [entry for entry in diagnostics if entry["severity"] == "error"]
    used_sorry = any("uses 'sorry'" in entry["data"] for entry in diagnostics)
    if result.stderr:
        raise ValueError(result.stderr.strip())
    return result.returncode, errors, used_sorry


def check_case(case, modules, source, lean, env):
    if "mapping" in case:
        model, goal, proof = project_source_mapping(case, modules)
    elif "sources" in case or "theory" in case:
        parts = []
        for rel in case.get("sources", []):
            path = (ROOT / rel).resolve(strict=True)
            if not path.is_relative_to(ROOT) or path.suffix != ".lean":
                raise ValueError(f"invalid fixture source: {rel}")
            parts.append(path.read_text(encoding="utf-8"))
        if case.get("theory"):
            parts.append(case["theory"])
        model = "\n".join(parts)
        goal = case["goal"]
        proof = case["proof"]
    else:
        model = theory(modules, case["modules"])
        goal = case["goal"]
        proof = case["proof"]
    prefix = f"import CWE.Material\nimport CWE.Provenance\n\n{model}\n\nexample : (\n{goal}\n) :=\n"
    proof = proof.rstrip("\n") + "\n"
    proof_start = prefix.count("\n") + 1
    proof_lines = range(proof_start, proof_start + proof.count("\n"))
    returncode, errors, used_sorry = run_lean(source, prefix + proof, lean, env)
    if case.get("accepted", True):
        if used_sorry:
            raise ValueError("Lean reported an admitted proof")
        if returncode == 0 and not errors:
            return
        expectation = "expected Lean to accept the proof"
    else:
        if used_sorry and "sorry" in proof:
            return
        if not used_sorry and returncode == 1 and errors and all(
            proof_mismatch(entry, source, proof_lines) for entry in errors
        ):
            return
        expectation = "expected Lean to reject the submitted proof"
    messages = "\n".join(entry["data"] for entry in errors)
    raise ValueError(f"{expectation} (Lean exit {returncode})\n{messages}".rstrip())


def check_module(module_name, modules, source, lean, env):
    model = theory(modules, [module_name])
    returncode, errors, used_sorry = run_lean(
        source, f"import CWE.Material\nimport CWE.Provenance\n\n{model}\n", lean, env
    )
    if used_sorry:
        raise ValueError(f"module {module_name} uses sorry")
    if returncode != 0 or errors:
        messages = "\n".join(entry["data"] for entry in errors)
        raise ValueError(f"module {module_name} failed to compile (Lean exit {returncode})\n{messages}".rstrip())


def membership(catalogue, view_id):
    view = next(v for v in catalogue["views"] if v["id"] == view_id)
    weaknesses = {e["id"] for e in catalogue["entries"]}
    children = defaultdict(set)
    for group in catalogue["groupings"]:
        children[group["id"]].update(
            int(edge["CWE_ID"]) for edge in group["members"] if int(edge["View_ID"]) == view_id
        )
    if view["type"] == "Graph":
        for entry in catalogue["entries"]:
            for edge in entry["relationships"]:
                if edge["nature"] == "ChildOf" and edge["view"] == view_id:
                    children[edge["target"]].add(entry["id"])
    pending = [int(root["CWE_ID"]) for root in view["members"]]
    visited = set()
    while pending:
        member = pending.pop()
        if member in visited:
            continue
        visited.add(member)
        pending.extend(children[member])
    return visited & weaknesses


def check_inventory(index, all_cases):
    catalogue = json.loads((CWE / index["catalogue"]).read_bytes())
    entries = {e["id"]: e for e in catalogue["entries"]}
    cov_by_id = {c["id"]: c for c in index["coverage"]}
    v1194 = membership(catalogue, 1194)
    software_ids = {i for i, e in entries.items() if e["status"] != "Deprecated" and i not in v1194}

    issues = []
    missing_sw = sorted(software_ids - set(cov_by_id))
    if missing_sw:
        issues.append(f"missing software CWE definitions: {missing_sw}")

    empty_clauses = []
    broken_cases = []
    for c in index["coverage"]:
        if not c.get("definition") or not c.get("clauses"):
            issues.append(f"CWE-{c['id']} missing definition or clauses")
            continue
        for idx, cl in enumerate(c["clauses"]):
            if not cl.get("models") or not cl.get("cases"):
                empty_clauses.append((c["id"], idx))
            for cn in cl.get("cases", []):
                if cn not in all_cases:
                    broken_cases.append((c["id"], cn))
    if empty_clauses:
        issues.append(f"clauses without models or cases: {len(empty_clauses)} (sample: {empty_clauses[:5]})")
    if broken_cases:
        issues.append(f"broken coverage case references: {len(broken_cases)} (sample: {broken_cases[:5]})")

    pp_by_view = {}
    for rel in index["parent_proofs"]:
        for cn in rel.get("transfers", []) + rel.get("boundaries", []):
            if cn not in all_cases:
                issues.append(f"broken parent_proofs case {cn} on {rel['child']}->{rel['parent']}")
        if not rel.get("transfers") or not rel.get("boundaries"):
            issues.append(
                f"incomplete parent_proofs {rel['child']}->{rel['parent']} "
                f"(transfers={len(rel.get('transfers', []))}, boundaries={len(rel.get('boundaries', []))})"
            )
        for v in rel["views"]:
            pp_by_view[(v, rel["child"], rel["parent"])] = rel

    for view_id in (1000, 1003):
        missing_edges = []
        for cid in sorted(software_ids):
            for edge in entries[cid]["relationships"]:
                if edge["nature"] != "ChildOf" or edge["view"] != view_id:
                    continue
                pid = edge["target"]
                if entries[pid]["status"] == "Deprecated":
                    continue
                if (view_id, cid, pid) not in pp_by_view:
                    missing_edges.append((cid, pid))
        if missing_edges:
            issues.append(
                f"View-{view_id} software ChildOf missing parent_proofs: {len(missing_edges)} "
                f"(sample: {missing_edges[:10]})"
            )

    print(
        f"Inventory: software={len(software_ids & set(cov_by_id))}/{len(software_ids)}, "
        f"total_covered={len(cov_by_id)}, parent_proofs={len(index['parent_proofs'])}, "
        f"cases={len(all_cases)}"
    )
    if issues:
        for issue in issues:
            print(f"GAP: {issue}", file=sys.stderr)
        return 1
    print("PASS software inventory complete (View-1000 & View-1003)")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", help="case names, or the smoke suite when omitted")
    parser.add_argument("--all", action="store_true", help="check every registered proof and rejection")
    parser.add_argument("--all-source", action="store_true", help="check every registered source-mapping case")
    parser.add_argument("--base-corpus", action="store_true", help="check migrated witness base-corpus fixtures")
    parser.add_argument("--check-modules", nargs="*", help="compile named modules (or all modules when empty)")
    parser.add_argument("--check-inventory", action="store_true", help="verify software CWE coverage & parent proofs")
    parser.add_argument("--lean", type=Path, help="path to Lean when it is outside PATH")
    parser.add_argument("-j", "--jobs", type=int, default=1, help="parallel Lean worker threads")
    args = parser.parse_args()

    index = json.loads((CWE / "index.json").read_bytes())
    proofs = json.loads((CWE / index["cases"]).read_bytes())
    rejections = json.loads((ROOT / "tests" / "rejections.json").read_bytes())
    source_mappings = (
        json.loads((CWE / index["source_mappings"]).read_bytes())
        if "source_mappings" in index
        else []
    )
    source_rej_path = ROOT / "tests" / "source-rejections.json"
    source_rejections = json.loads(source_rej_path.read_bytes()) if source_rej_path.exists() else []
    base_corpus_path = ROOT / "tests" / "fixtures" / "offline" / "base-corpus.json"
    base_corpus = json.loads(base_corpus_path.read_bytes()) if base_corpus_path.exists() else []

    all_cases = {
        case["name"]: case
        for case in proofs + rejections + source_mappings + source_rejections + base_corpus
    }

    if args.check_inventory:
        return check_inventory(index, all_cases)

    if args.all and args.cases:
        parser.error("choose --all or name individual cases")

    lean = str(args.lean.absolute()) if args.lean else "lean"
    base_env = os.environ.copy()
    base_env.pop("LEAN_PATH", None)
    version = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    try:
        result = subprocess.run(
            [lean, "--version"], cwd=ROOT, env=base_env, capture_output=True,
            encoding="utf-8", timeout=60,
        )
    except (OSError, subprocess.TimeoutExpired) as error:
        parser.error(str(error))
    if result.returncode or f"version {version}," not in result.stdout:
        parser.error(f"expected Lean {version}. {result.stdout.strip()} {result.stderr.strip()}")

    if args.check_modules is not None:
        mod_names = args.check_modules or sorted(index["modules"])
        for m in mod_names:
            if m not in index["modules"]:
                parser.error(f"unknown module: {m}")
        failures = 0
        with TemporaryDirectory(prefix="vulnology-mods-") as directory:
            base = Path(directory).resolve()
            env = build_support_oleans(base / "olean", lean, base_env)
            def run_one(idx, mname):
                src = base / f"Mod{idx}.lean"
                check_module(mname, index["modules"], src, lean, env)
                return mname
            with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
                futs = {pool.submit(run_one, i, m): m for i, m in enumerate(mod_names)}
                for fut in as_completed(futs):
                    m = futs[fut]
                    try:
                        fut.result()
                    except (KeyError, ValueError, OSError, subprocess.TimeoutExpired) as error:
                        print(f"FAIL module {m}: {error}", file=sys.stderr, flush=True)
                        failures += 1
                    else:
                        print(f"PASS module {m}", flush=True)
        print(f"{len(mod_names) - failures}/{len(mod_names)} modules compiled")
        return int(failures > 0)

    if args.all:
        names = [c["name"] for c in proofs + rejections]
    elif args.all_source:
        names = [c["name"] for c in source_mappings + source_rejections]
    elif args.base_corpus:
        names = [c["name"] for c in base_corpus]
    elif args.cases:
        names = args.cases
    else:
        names = list(SMOKE_CASES)

    for name in names:
        if name not in all_cases:
            parser.error(f"unknown case: {name}")

    failures = 0
    with TemporaryDirectory(prefix="vulnology-tests-") as directory:
        base = Path(directory).resolve()
        env = build_support_oleans(base / "olean", lean, base_env)

        def run_one(idx, name):
            src = base / f"Case{idx}.lean"
            check_case(all_cases[name], index["modules"], src, lean, env)
            return name

        if args.jobs <= 1:
            source = base / "Case.lean"
            for name in names:
                try:
                    check_case(all_cases[name], index["modules"], source, lean, env)
                except (KeyError, ValueError, OSError, subprocess.TimeoutExpired) as error:
                    print(f"FAIL {name}: {error}", file=sys.stderr, flush=True)
                    failures += 1
                else:
                    print(f"PASS {name}", flush=True)
        else:
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                futs = {pool.submit(run_one, i, name): name for i, name in enumerate(names)}
                for fut in as_completed(futs):
                    name = futs[fut]
                    try:
                        fut.result()
                    except (KeyError, ValueError, OSError, subprocess.TimeoutExpired) as error:
                        print(f"FAIL {name}: {error}", file=sys.stderr, flush=True)
                        failures += 1
                    else:
                        print(f"PASS {name}", flush=True)

    print(f"{len(names) - failures}/{len(names)} cases passed")
    return int(failures > 0)


if __name__ == "__main__":
    sys.exit(main())
