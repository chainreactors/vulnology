"""Verify Vulnology Lean 4.19.0 proofs, modules, and source-bound cases."""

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
SUPPORT_THEORIES = {
    (THEORIES / "material.lean").resolve(),
    (THEORIES / "provenance.lean").resolve(),
}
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

IDENT = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
MISMATCH_PREFIXES = (
    "tactic 'rfl' failed, the left-hand side",
    "tactic 'rfl' failed, equality expected",
    "type mismatch\n",
    "application type mismatch\n",
    "tactic 'decide' failed for proposition",
    "failed to synthesize\n  Decidable",
)


def read_json(path: Path):
    return json.loads(path.read_bytes())


def sha256(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def build_oleans(out_dir: Path, lean: str, base_env: dict) -> dict:
    libdir = subprocess.run(
        [lean, "--print-libdir"], cwd=ROOT, env=base_env,
        capture_output=True, encoding="utf-8", timeout=60, check=True,
    ).stdout.strip()
    pkg = out_dir / "CWE"
    pkg.mkdir(parents=True, exist_ok=True)
    for src_name, mod_name in (("material.lean", "Material"), ("provenance.lean", "Provenance")):
        src = pkg / f"{mod_name}.lean"
        out = pkg / f"{mod_name}.olean"
        src.write_text(f"import Lean\n\n{(THEORIES / src_name).read_text(encoding='utf-8')}", encoding="utf-8", newline="\n")
        res = subprocess.run(
            [lean, "-R", str(out_dir), "-o", str(out), str(src)],
            cwd=ROOT, env=base_env, capture_output=True, encoding="utf-8", timeout=120,
        )
        if res.returncode:
            raise RuntimeError(f"failed to compile CWE.{mod_name}: {res.stdout}\n{res.stderr}".strip())
    env = base_env.copy()
    env["LEAN_PATH"] = f"{out_dir}{os.pathsep}{libdir}"
    return env


def load_theory(modules: dict, roots: list[str]) -> str:
    files, active, done = {}, set(), set()

    def visit(name: str):
        if name in done:
            return
        if name in active:
            raise ValueError(f"cyclic module dependency: {name}")
        active.add(name)
        for dep in modules[name].get("requires", []):
            visit(dep)
        for rel in modules[name]["sources"]:
            path = (CWE / rel).resolve(strict=True)
            if not path.is_relative_to(ROOT) or path.suffix != ".lean":
                raise ValueError(f"invalid Lean source: {rel}")
            if path not in SUPPORT_THEORIES:
                files[path] = None
        active.remove(name)
        done.add(name)

    for root in roots:
        visit(root)
    return "\n".join(p.read_text(encoding="utf-8") for p in files)


def read_checked(root: Path, desc: dict) -> bytes:
    rel = desc["path"]
    if PurePosixPath(rel).is_absolute() or ".." in PurePosixPath(rel).parts or "\\" in rel or ":" in rel:
        raise ValueError(f"source path escapes root: {rel}")
    path = (root / rel).resolve(strict=True)
    if not path.is_relative_to(root) or not path.is_file():
        raise ValueError(f"invalid source path: {rel}")
    digest = desc["sha256"]
    if not isinstance(digest, str) or not SHA256.fullmatch(digest):
        raise ValueError(f"invalid sha256 for {rel}")
    raw = path.read_bytes()
    if sha256(raw) != digest:
        raise ValueError(f"digest mismatch: {rel}")
    return raw


def load_mapping(case: dict, modules: dict) -> tuple[str, str, str]:
    root = (CWE / case["root"]).resolve(strict=True)
    if not root.is_relative_to(ROOT):
        raise ValueError(f"mapping root escapes repo: {case['root']}")
    map_path = (root / case["mapping"]).resolve(strict=True)
    proof_path = (root / case["proofs"]).resolve(strict=True)
    if not map_path.is_relative_to(root) or not proof_path.is_relative_to(root):
        raise ValueError(f"mapping/proofs path escapes root: {case['name']}")

    mapping = read_json(map_path)
    candidates = read_json(proof_path)
    if mapping.get("format") != "witness-source-mapping/1":
        raise ValueError(f"unsupported mapping format: {case['name']}")

    profiles = [p.removeprefix("cwe/") for p in mapping.get("profiles", [])]
    libs = load_theory(modules, profiles) if profiles else ""

    sources = {}
    for src in mapping["sources"]:
        sid = src["id"]
        if sid in sources:
            raise ValueError(f"duplicate source id: {sid}")
        sources[sid] = (src, read_checked(root, src))

    model_desc = mapping["model"]
    model_text = read_checked(root, model_desc).decode("utf-8")
    obligations = mapping["obligations"]
    ob_names = {item["name"] for item in obligations}

    snippets, refs_by_sym, bound = [], defaultdict(list), set()
    for b in mapping["bindings"]:
        sym = b["declaration"]
        if not IDENT.fullmatch(sym) or sym.startswith(("_witness_", "GroundedSource.")):
            raise ValueError(f"invalid binding declaration: {sym}")
        src_desc, raw = sources[b["source"]]
        start, end = b["start_byte"], b["end_byte"]
        if not (0 <= start < end <= len(raw)):
            raise ValueError(f"invalid byte span {start}..{end} for {b['source']}")
        chunk = raw[start:end]
        if sha256(chunk) != b["sha256"]:
            raise ValueError(f"fragment digest mismatch: {case['name']}")
        if b["mode"] == "direct-lean" and (src_desc["path"], src_desc["sha256"]) != (
            model_desc["path"], model_desc["sha256"],
        ):
            raise ValueError("direct-lean source must match model bytes")
        bound.update(b["obligations"])
        refs_by_sym[sym].append(f"source:{src_desc['id']}@sha256:{src_desc['sha256']}:{start}-{end}")
        snippets.append(chunk.decode("utf-8"))

    if bound != ob_names:
        raise ValueError(f"unbound obligations: {case['name']}")

    q = lambda s: json.dumps(s, ensure_ascii=False)
    defs = "\n".join(f"def snippet{i} : String := {q(s)}" for i, s in enumerate(snippets))
    attrs = "\n".join(f"attribute [source_ref {' '.join(map(q, rs))}] {sym}" for sym, rs in refs_by_sym.items())
    model = "\n".join([libs, "namespace GroundedSource", defs, "end GroundedSource", model_text, attrs])

    stmts = [item["statement"] for item in obligations] + [mapping["claim"]]
    goal = "\n ∧ ".join(f"(\n{s}\n)" for s in stmts)

    cand_obs = candidates["obligations"]
    if set(cand_obs) != ob_names:
        raise ValueError(f"candidate obligations mismatch: {case['name']}")
    terms = [cand_obs[item["name"]] for item in obligations] + [candidates["claim"]]
    lines = ["by"] + [f"  have obligation{i} : (\n{s}\n) := (\n{t}\n)" for i, (s, t) in enumerate(zip(stmts, terms))]
    expr = f"obligation{len(stmts) - 1}"
    for i in reversed(range(len(stmts) - 1)):
        expr = f"And.intro obligation{i} ({expr})"
    lines.append(f"  exact {expr}")
    return model, goal, "\n".join(lines)


def is_proof_mismatch(diag: dict, path: Path, proof_lines: range) -> bool:
    start = diag["pos"]["line"]
    end = (diag.get("endPos") or {}).get("line", start)
    if Path(diag["fileName"]) not in (path, Path(path.name)) or start not in proof_lines:
        return False
    if end not in proof_lines or end < start:
        return False
    msg, kind = diag["data"], diag["kind"]
    if kind == "Tactic.unsolvedGoals":
        return msg.startswith("unsolved goals\n")
    if kind != "[anonymous]":
        return False
    return (
        msg.startswith(MISMATCH_PREFIXES)
        or (msg.startswith("type mismatch, term\n")
            and "\nafter simplification has type\n" in msg
            and "\nbut is expected to have type\n" in msg)
        or (msg.startswith("tactic 'decide' proved that the proposition\n") and msg.endswith("\nis false"))
    )


def run_lean(path: Path, code: str, lean: str, env: dict):
    path.write_text(code, encoding="utf-8", newline="\n")
    res = subprocess.run(
        [lean, "--tstack=65536", "--json", str(path)],
        cwd=ROOT, env=env, capture_output=True, encoding="utf-8", timeout=120,
    )
    if res.stderr:
        raise ValueError(res.stderr.strip())
    diags = [json.loads(line) for line in res.stdout.splitlines() if line.strip()]
    errors = [d for d in diags if d["severity"] == "error"]
    sorry = any("uses 'sorry'" in d["data"] for d in diags)
    return res.returncode, errors, sorry


def verify_case(case: dict, modules: dict, path: Path, lean: str, env: dict):
    if "mapping" in case:
        model, goal, proof = load_mapping(case, modules)
    elif "sources" in case or "theory" in case:
        parts = []
        for rel in case.get("sources", []):
            src = (ROOT / rel).resolve(strict=True)
            if not src.is_relative_to(ROOT) or src.suffix != ".lean":
                raise ValueError(f"invalid fixture source: {rel}")
            parts.append(src.read_text(encoding="utf-8"))
        if case.get("theory"):
            parts.append(case["theory"])
        model, goal, proof = "\n".join(parts), case["goal"], case["proof"]
    else:
        model, goal, proof = load_theory(modules, case["modules"]), case["goal"], case["proof"]

    prefix = f"import CWE.Material\nimport CWE.Provenance\n\n{model}\n\nexample : (\n{goal}\n) :=\n"
    proof = proof.rstrip("\n") + "\n"
    start = prefix.count("\n") + 1
    lines = range(start, start + proof.count("\n"))
    rc, errors, sorry = run_lean(path, prefix + proof, lean, env)

    if case.get("accepted", True):
        if sorry:
            raise ValueError("Lean reported an admitted proof")
        if rc == 0 and not errors:
            return
        want = "expected Lean to accept the proof"
    else:
        if sorry and "sorry" in proof:
            return
        if not sorry and rc == 1 and errors and all(is_proof_mismatch(e, path, lines) for e in errors):
            return
        want = "expected Lean to reject the submitted proof"
    detail = "\n".join(e["data"] for e in errors)
    raise ValueError(f"{want} (Lean exit {rc})\n{detail}".rstrip())


def verify_module(name: str, modules: dict, path: Path, lean: str, env: dict):
    code = f"import CWE.Material\nimport CWE.Provenance\n\n{load_theory(modules, [name])}\n"
    rc, errors, sorry = run_lean(path, code, lean, env)
    if sorry:
        raise ValueError(f"module {name} uses sorry")
    if rc or errors:
        detail = "\n".join(e["data"] for e in errors)
        raise ValueError(f"module {name} failed (Lean exit {rc})\n{detail}".rstrip())


def run_tasks(tasks: list[tuple[str, callable]], jobs: int, noun: str) -> int:
    fails = 0
    if jobs <= 1:
        for label, fn in tasks:
            try:
                fn()
            except (KeyError, ValueError, OSError, subprocess.TimeoutExpired) as err:
                print(f"FAIL {label}: {err}", file=sys.stderr, flush=True)
                fails += 1
            else:
                print(f"PASS {label}", flush=True)
    else:
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            futs = {pool.submit(fn): label for label, fn in tasks}
            for fut in as_completed(futs):
                label = futs[fut]
                try:
                    fut.result()
                except (KeyError, ValueError, OSError, subprocess.TimeoutExpired) as err:
                    print(f"FAIL {label}: {err}", file=sys.stderr, flush=True)
                    fails += 1
                else:
                    print(f"PASS {label}", flush=True)
    print(f"{len(tasks) - fails}/{len(tasks)} {noun} passed")
    return int(fails > 0)


def view_members(catalog: dict, view_id: int) -> set[int]:
    view = next(v for v in catalog["views"] if v["id"] == view_id)
    weaknesses = {e["id"] for e in catalog["entries"]}
    children = defaultdict(set)
    for g in catalog["groupings"]:
        children[g["id"]].update(int(m["CWE_ID"]) for m in g["members"] if int(m["View_ID"]) == view_id)
    if view["type"] == "Graph":
        for e in catalog["entries"]:
            for r in e["relationships"]:
                if r["nature"] == "ChildOf" and r["view"] == view_id:
                    children[r["target"]].add(e["id"])
    pending = [int(m["CWE_ID"]) for m in view["members"]]
    seen = set()
    while pending:
        cid = pending.pop()
        if cid not in seen:
            seen.add(cid)
            pending.extend(children[cid])
    return seen & weaknesses


def check_inventory(index: dict, cases: dict) -> int:
    catalog = read_json(CWE / index["catalogue"])
    entries = {e["id"]: e for e in catalog["entries"]}
    covered = {c["id"]: c for c in index["coverage"]}
    hw = view_members(catalog, 1194)
    sw = {i for i, e in entries.items() if e["status"] != "Deprecated" and i not in hw}

    issues = []
    if missing := sorted(sw - set(covered)):
        issues.append(f"missing software CWE definitions: {missing}")

    empty_clauses, broken = [], []
    for c in index["coverage"]:
        if not c.get("definition") or not c.get("clauses"):
            issues.append(f"CWE-{c['id']} missing definition or clauses")
            continue
        for i, cl in enumerate(c["clauses"]):
            if not cl.get("models") or not cl.get("cases"):
                empty_clauses.append((c["id"], i))
            for name in cl.get("cases", []):
                if name not in cases:
                    broken.append((c["id"], name))
    if empty_clauses:
        issues.append(f"empty clauses: {len(empty_clauses)} (sample: {empty_clauses[:5]})")
    if broken:
        issues.append(f"broken case refs: {len(broken)} (sample: {broken[:5]})")

    pp_map = {}
    for rel in index["parent_proofs"]:
        for name in rel.get("transfers", []) + rel.get("boundaries", []):
            if name not in cases:
                issues.append(f"broken parent_proofs case {name} on {rel['child']}->{rel['parent']}")
        if not rel.get("transfers") or not rel.get("boundaries"):
            issues.append(f"incomplete parent_proofs {rel['child']}->{rel['parent']}")
        for v in rel["views"]:
            pp_map[(v, rel["child"], rel["parent"])] = rel

    for vid in (1000, 1003):
        missing_edges = [
            (cid, r["target"])
            for cid in sorted(sw)
            for r in entries[cid]["relationships"]
            if r["nature"] == "ChildOf" and r["view"] == vid
            and entries[r["target"]]["status"] != "Deprecated"
            and (vid, cid, r["target"]) not in pp_map
        ]
        if missing_edges:
            issues.append(f"View-{vid} missing parent_proofs: {len(missing_edges)} (sample: {missing_edges[:10]})")

    print(
        f"Inventory: software={len(sw & set(covered))}/{len(sw)}, "
        f"total_covered={len(covered)}, parent_proofs={len(index['parent_proofs'])}, cases={len(cases)}"
    )
    for issue in issues:
        print(f"GAP: {issue}", file=sys.stderr)
    if not issues:
        print("PASS software inventory complete (View-1000 & View-1003)")
    return int(bool(issues))


def strip_comments(text: str) -> str:
    out, i, n, depth, in_str = [], 0, len(text), 0, False
    while i < n:
        if depth == 0 and text[i] == '"':
            in_str = not in_str
            out.append(text[i])
            i += 1
        elif in_str:
            step = 2 if text[i] == "\\" and i + 1 < n else 1
            out.append(text[i : i + step])
            i += step
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0 and text[i : i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def check_soundness(index: dict) -> int:
    reg = {(CWE / s).resolve() for m in index["modules"].values() for s in m["sources"]}
    reg |= {(CWE / a["source"]).resolve() for a in index.get("source_aggregates", [])}

    files = sorted((ROOT / "vulnlib").rglob("*.lean"))
    issues = []
    for path in files:
        rel = path.relative_to(ROOT).as_posix()
        if path.resolve() not in reg:
            issues.append(f"orphan Lean file: {rel}")
        clean = strip_comments(path.read_text(encoding="utf-8"))
        if re.search(r"\bsorry\b", clean):
            issues.append(f"contains sorry: {rel}")
        if re.search(r"^\s*(?:private\s+)?axiom\b", clean, re.MULTILINE):
            issues.append(f"declares axiom: {rel}")
        if re.search(r"^\s*(?:private\s+)?unsafe\b", clean, re.MULTILINE):
            issues.append(f"declares unsafe: {rel}")

    print(f"Soundness: scanned {len(files)} Lean files in vulnlib/")
    for issue in issues:
        print(f"FAIL {issue}", file=sys.stderr)
    if not issues:
        print("PASS soundness checks (sorry=0, axiom=0, unsafe=0, orphan=0)")
    return int(bool(issues))


def shard(items: list, spec: str | None) -> list:
    if not spec:
        return items
    parts = spec.split("/")
    if len(parts) != 2 or not all(p.isdigit() for p in parts):
        raise ValueError(f"invalid --shard '{spec}', expected K/N")
    idx, total = int(parts[0]), int(parts[1])
    if not (1 <= idx <= total):
        raise ValueError(f"invalid --shard '{spec}', must satisfy 1 <= K <= N")
    return [x for i, x in enumerate(items) if i % total == idx - 1]


def changed_targets(base_ref: str, index: dict, case_files: dict, cases: dict) -> tuple[list[str], list[str]]:
    res = subprocess.run(
        ["git", "diff", "--name-only", base_ref, "HEAD"],
        cwd=ROOT, capture_output=True, encoding="utf-8", timeout=60,
    )
    if res.returncode:
        raise ValueError(f"git diff against {base_ref} failed: {res.stderr.strip()}")
    changed = {line.strip().replace("\\", "/") for line in res.stdout.splitlines() if line.strip()}
    if not changed:
        return [], []

    lean_paths = {(ROOT / p).resolve() for p in changed if p.startswith("vulnlib/") and p.endswith(".lean") and (ROOT / p).exists()}
    mods = {
        name for name, m in index["modules"].items()
        if any((CWE / s).resolve() in lean_paths for s in m["sources"])
    }

    hit_cases = set()
    for rel, current in case_files.items():
        if rel not in changed:
            continue
        old = subprocess.run(["git", "show", f"{base_ref}:{rel}"], cwd=ROOT, capture_output=True, encoding="utf-8", timeout=60)
        old_map = {c["name"]: c for c in json.loads(old.stdout)} if old.returncode == 0 else {}
        hit_cases.update(c["name"] for c in current if old_map.get(c["name"]) != c)

    fixtures = {p for p in changed if p.startswith("tests/fixtures/")}
    if fixtures:
        for name, c in cases.items():
            if "mapping" in c:
                root_rel = (CWE / c["root"]).resolve().relative_to(ROOT).as_posix()
                if f"{root_rel}/{c['mapping']}" in fixtures:
                    hit_cases.add(name)
                    continue
                mpath = (CWE / c["root"] / c["mapping"]).resolve()
                if mpath.exists() and any(f"{root_rel}/{s['path']}" in fixtures for s in read_json(mpath).get("sources", [])):
                    hit_cases.add(name)
            elif set(c.get("sources", [])) & fixtures:
                hit_cases.add(name)

    if mods:
        hit_cases.update(name for name, c in cases.items() if set(c.get("modules", [])) & mods)

    return sorted(mods), sorted(hit_cases)


def check_lean_version(lean: str, env: dict):
    version = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    res = subprocess.run([lean, "--version"], cwd=ROOT, env=env, capture_output=True, encoding="utf-8", timeout=60)
    if res.returncode or f"version {version}," not in res.stdout:
        raise ValueError(f"expected Lean {version}. {res.stdout.strip()} {res.stderr.strip()}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", help="case names (default: smoke suite)")
    parser.add_argument("--all", action="store_true", help="check all proofs and rejections")
    parser.add_argument("--all-source", action="store_true", help="check all source mappings and rejections")
    parser.add_argument("--base-corpus", action="store_true", help="check offline base corpus")
    parser.add_argument("--check-modules", nargs="*", help="compile named modules (or all when omitted)")
    parser.add_argument("--check-inventory", action="store_true", help="verify CWE coverage and parent proofs")
    parser.add_argument("--soundness", action="store_true", help="scan vulnlib/ for sorry, axiom, unsafe, orphans")
    parser.add_argument("--changed", metavar="REF", help="verify modules and cases changed since REF")
    parser.add_argument("--shard", metavar="K/N", help="run only shard K of N (1-indexed)")
    parser.add_argument("--lean", type=Path, help="path to lean binary outside PATH")
    parser.add_argument("-j", "--jobs", type=int, default=1, help="parallel Lean workers")
    args = parser.parse_args()

    index = read_json(CWE / "index.json")
    proofs = read_json(CWE / index["cases"])
    rejections = read_json(ROOT / "tests" / "rejections.json")
    sources = read_json(CWE / index["source_mappings"]) if "source_mappings" in index else []
    src_rej_file = ROOT / "tests" / "source-rejections.json"
    source_rejections = read_json(src_rej_file) if src_rej_file.exists() else []
    corpus_file = ROOT / "tests" / "fixtures" / "offline" / "base-corpus.json"
    corpus = read_json(corpus_file) if corpus_file.exists() else []

    case_files = {
        f"vulnlib/cwe/{index['cases']}": proofs,
        "tests/rejections.json": rejections,
        "tests/source-rejections.json": source_rejections,
        "tests/fixtures/offline/base-corpus.json": corpus,
    }
    if "source_mappings" in index:
        case_files[f"vulnlib/cwe/{index['source_mappings']}"] = sources

    cases = {c["name"]: c for c in proofs + rejections + sources + source_rejections + corpus}

    if args.check_inventory:
        return check_inventory(index, cases)
    if args.soundness:
        return check_soundness(index)
    if args.all and args.cases:
        parser.error("choose --all or name individual cases")
    if args.shard:
        try:
            shard([], args.shard)
        except ValueError as err:
            parser.error(str(err))

    lean = str(args.lean.absolute()) if args.lean else "lean"
    base_env = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}
    try:
        check_lean_version(lean, base_env)
    except (OSError, ValueError, subprocess.TimeoutExpired) as err:
        parser.error(str(err))

    with TemporaryDirectory(prefix="vulnology-") as tmp:
        base = Path(tmp).resolve()
        env = build_oleans(base / "olean", lean, base_env)
        mods = index["modules"]

        if args.changed:
            hit_mods, hit_cases = changed_targets(args.changed, index, case_files, cases)
            hit_mods, hit_cases = shard(hit_mods, args.shard), shard(hit_cases, args.shard)
            print(f"Changed since {args.changed}: {len(hit_mods)} module(s), {len(hit_cases)} case(s)", flush=True)
            if not hit_mods and not hit_cases:
                print("PASS no Lean modules or cases changed")
                return 0
            tasks = [
                (f"module {m}", lambda m=m, i=i: verify_module(m, mods, base / f"M{i}.lean", lean, env))
                for i, m in enumerate(hit_mods)
            ] + [
                (n, lambda n=n, i=i: verify_case(cases[n], mods, base / f"C{i}.lean", lean, env))
                for i, n in enumerate(hit_cases)
            ]
            return run_tasks(tasks, args.jobs, "changed targets")

        if args.check_modules is not None:
            names = args.check_modules or sorted(mods)
            for m in names:
                if m not in mods:
                    parser.error(f"unknown module: {m}")
            names = shard(names, args.shard)
            tasks = [
                (f"module {m}", lambda m=m, i=i: verify_module(m, mods, base / f"M{i}.lean", lean, env))
                for i, m in enumerate(names)
            ]
            return run_tasks(tasks, args.jobs, "modules")

        if args.all:
            names = [c["name"] for c in proofs + rejections]
        elif args.all_source:
            names = [c["name"] for c in sources + source_rejections]
        elif args.base_corpus:
            names = [c["name"] for c in corpus]
        elif args.cases:
            names = args.cases
        else:
            names = list(SMOKE_CASES)

        for n in names:
            if n not in cases:
                parser.error(f"unknown case: {n}")
        names = shard(names, args.shard)
        tasks = [
            (n, lambda n=n, i=i: verify_case(cases[n], mods, base / f"C{i}.lean", lean, env))
            for i, n in enumerate(names)
        ]
        return run_tasks(tasks, args.jobs, "cases")


if __name__ == "__main__":
    sys.exit(main())
