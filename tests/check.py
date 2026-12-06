"""Verify Vulnology Lean 4.19.0 proofs, Lake modules, and source-bound cases."""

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
VULNOLOGY_DIR = ROOT / "Vulnology"
LAKE_OLEAN_DIR = ROOT / ".lake" / "build" / "lib" / "lean"

MATERIAL_MOD = "Vulnology.Theories.Material"
PROVENANCE_MOD = "Vulnology.Theories.Provenance"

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
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
AXIOMS_LIST_RE = re.compile(r"^'[^']+' depends on axioms: \[([^\]]*)\]\Z")
AXIOMS_NONE_RE = re.compile(r"^'[^']+' does not depend on any axioms\Z")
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


def resolve_toolchain(lean_arg: Path | None, lake_arg: Path | None) -> tuple[str, str, dict]:
    env = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}
    if lean_arg is not None:
        lean_path = lean_arg.resolve()
        lean = str(lean_path)
        env["PATH"] = f"{lean_path.parent}{os.pathsep}{env.get('PATH', '')}"
        if lake_arg is not None:
            lake = str(lake_arg.resolve())
        else:
            cand = lean_path.parent / f"lake{lean_path.suffix}"
            lake = str(cand) if cand.exists() else "lake"
    else:
        lean = "lean"
        lake = str(lake_arg.resolve()) if lake_arg is not None else "lake"
    return lean, lake, env


def check_lean_version(lean: str, env: dict) -> str:
    want = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().rsplit(":", 1)[-1].lstrip("v")
    out = subprocess.run(
        [lean, "--version"], cwd=ROOT, env=env, capture_output=True, encoding="utf-8", timeout=60,
    )
    if out.returncode:
        raise ValueError(f"failed to run {lean}: {out.stderr.strip() or out.stdout.strip()}")
    if f"version {want}," not in out.stdout and f"version {want} " not in out.stdout:
        raise ValueError(f"expected Lean {want} (from lean-toolchain), found: {out.stdout.strip()}")
    libdir = subprocess.run(
        [lean, "--print-libdir"], cwd=ROOT, env=env, capture_output=True, encoding="utf-8", timeout=60, check=True,
    ).stdout.strip()
    return libdir


def lake_build(lake: str, env: dict, targets: list[str]) -> None:
    if not targets:
        return
    # Batch targets so Windows/POSIX command-line length limits are never exceeded
    batch_size = 64
    for i in range(0, len(targets), batch_size):
        batch = targets[i : i + batch_size]
        res = subprocess.run(
            [lake, "build", *batch],
            cwd=ROOT, env=env, capture_output=True, encoding="utf-8", timeout=600,
        )
        if res.returncode != 0:
            detail = "\n".join(x for x in (res.stdout.strip(), res.stderr.strip()) if x)
            raise RuntimeError(f"lake build failed for {batch[:5]}:\n{detail}")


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


def mapping_profiles(case: dict) -> list[str]:
    root = (CWE / case["root"]).resolve(strict=True)
    if not root.is_relative_to(ROOT):
        return []
    map_path = (root / case["mapping"]).resolve(strict=True)
    if not map_path.is_relative_to(root):
        return []
    mapping = read_json(map_path)
    return [p.removeprefix("cwe/") for p in mapping.get("profiles", [])]


def load_mapping(case: dict) -> tuple[list[str], str, str, str]:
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
    model = "\n".join(["namespace GroundedSource", defs, "end GroundedSource", model_text, attrs])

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
    return profiles, model, goal, "\n".join(lines)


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


def parse_kernel_axioms(diags: list[dict], decl_name: str) -> list[str]:
    """Extract and validate exact kernel axiom footprint reported by `#print axioms`."""
    prefix = f"'{decl_name}' "
    for d in diags:
        if d.get("severity") != "information":
            continue
        data = d.get("data", "").strip()
        if not data.startswith(prefix):
            continue
        if AXIOMS_NONE_RE.match(data):
            return []
        m = AXIOMS_LIST_RE.match(data)
        if m:
            raw = m.group(1).strip()
            return [x.strip() for x in raw.split(",") if x.strip()] if raw else []
    raise ValueError(f"Lean did not report kernel axioms for {decl_name}")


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
    return res.returncode, errors, sorry, diags


def collect_needed_lean_modules(case_list: list[dict], modules: dict) -> list[str]:
    needed: set[str] = set()
    for c in case_list:
        if "mapping" in c:
            needed.add(MATERIAL_MOD)
            needed.add(PROVENANCE_MOD)
            for p in mapping_profiles(c):
                if p in modules:
                    needed.add(modules[p]["lean_module"])
        elif "modules" in c:
            for m in c["modules"]:
                if m in modules:
                    needed.add(modules[m]["lean_module"])
        else:
            # Check if offline fixture references material%/source_ref
            txt = c.get("theory", "") + c.get("goal", "") + c.get("proof", "")
            for rel in c.get("sources", []):
                p = (ROOT / rel).resolve()
                if p.exists():
                    txt += p.read_text(encoding="utf-8")
            if any(tok in txt for tok in ("material%", "material_json%", "CWE.Material", "Lean.", "FromJson")):
                needed.add(MATERIAL_MOD)
            if any(tok in txt for tok in ("source_ref", "CWE.Provenance")):
                needed.add(PROVENANCE_MOD)
    return sorted(needed)


def verify_case(case: dict, modules: dict, path: Path, lean: str, lean_env: dict):
    imports: list[str] = []
    if "mapping" in case:
        imports.extend([f"import {MATERIAL_MOD}", f"import {PROVENANCE_MOD}"])
        profiles, model, goal, proof = load_mapping(case)
        for p in profiles:
            imports.append(f"import {modules[p]['lean_module']}")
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
        if any(tok in model or tok in goal or tok in proof for tok in ("material%", "material_json%", "CWE.Material", "Lean.", "FromJson")):
            imports.append(f"import {MATERIAL_MOD}")
        if any(tok in model or tok in goal or tok in proof for tok in ("source_ref", "CWE.Provenance")):
            imports.append(f"import {PROVENANCE_MOD}")
    else:
        for m in case["modules"]:
            imports.append(f"import {modules[m]['lean_module']}")
        model, goal, proof = "", case["goal"], case["proof"]

    header = "\n".join(dict.fromkeys(imports))
    body = f"\n\n{model}\n" if model else ("\n" if header else "")
    proof = proof.rstrip("\n") + "\n"
    accepted = case.get("accepted", True)

    if accepted:
        prefix = f"{header}{body}\ntheorem _vulnology_check : (\n{goal}\n) :=\n"
        code = f"{prefix}{proof}\n#print axioms _vulnology_check\n"
    else:
        prefix = f"{header}{body}\nexample : (\n{goal}\n) :=\n"
        code = prefix + proof

    start = prefix.count("\n") + 1
    lines = range(start, start + proof.count("\n"))
    rc, errors, sorry, diags = run_lean(path, code, lean, lean_env)

    if accepted:
        if sorry:
            raise ValueError("Lean reported an admitted proof")
        if rc == 0 and not errors:
            axioms = parse_kernel_axioms(diags, "_vulnology_check")
            forbidden = [ax for ax in axioms if ax not in ALLOWED_AXIOMS]
            if forbidden:
                raise ValueError(f"forbidden kernel axioms: {forbidden}")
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


def run_tasks(tasks: list[tuple[str, callable]], jobs: int, noun: str) -> int:
    fails = 0
    if jobs <= 1:
        for label, fn in tasks:
            try:
                fn()
            except (KeyError, ValueError, RuntimeError, OSError, subprocess.TimeoutExpired) as err:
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
                except (KeyError, ValueError, RuntimeError, OSError, subprocess.TimeoutExpired) as err:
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
    all_pkg_files = sorted(VULNOLOGY_DIR.rglob("*.lean"))
    root_mod = ROOT / "Vulnology.lean"
    if root_mod.exists():
        all_pkg_files = [root_mod] + all_pkg_files

    issues = []
    # Every file under Vulnology/{CWE,Theories,Mod} must be registered in index.json
    managed_roots = (
        (VULNOLOGY_DIR / "CWE").resolve(),
        (VULNOLOGY_DIR / "Theories").resolve(),
        (VULNOLOGY_DIR / "Mod").resolve(),
    )
    for path in all_pkg_files:
        rp = path.resolve()
        rel = path.relative_to(ROOT).as_posix()
        if any(rp.is_relative_to(mr) for mr in managed_roots) and rp not in reg:
            issues.append(f"orphan Lean file: {rel}")

        clean = strip_comments(path.read_text(encoding="utf-8"))
        if re.search(r"\bsorry\b", clean):
            issues.append(f"contains sorry: {rel}")
        if re.search(r"^\s*(?:private\s+)?axiom\b", clean, re.MULTILINE):
            issues.append(f"declares axiom: {rel}")
        if re.search(r"^\s*(?:private\s+)?unsafe\b", clean, re.MULTILINE):
            issues.append(f"declares unsafe: {rel}")

    # Verify disjoint module file ownership and valid lean_module paths
    owners: dict[Path, list[str]] = defaultdict(list)
    for mname, m in index["modules"].items():
        lm = m.get("lean_module", "")
        if not lm:
            issues.append(f"module missing lean_module: {mname}")
        else:
            lm_path = ROOT / Path(*lm.split(".")).with_suffix(".lean")
            if not lm_path.exists():
                issues.append(f"missing lean_module file for {mname}: {lm_path.relative_to(ROOT).as_posix()}")
        for s in m["sources"]:
            p = (CWE / s).resolve()
            if not p.exists():
                issues.append(f"missing source for {mname}: {s}")
            owners[p].append(mname)
    for path, mods in owners.items():
        if len(mods) > 1:
            rel = path.relative_to(ROOT).as_posix()
            issues.append(f"file owned by multiple modules ({mods}): {rel}")

    print(f"Soundness: scanned {len(all_pkg_files)} native Lake Lean files in Vulnology/")
    for issue in issues:
        print(f"FAIL {issue}", file=sys.stderr)
    if not issues:
        print("PASS soundness checks (sorry=0, axiom=0, unsafe=0, orphan=0, duplicate_owner=0)")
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

    lean_paths = {
        (ROOT / p).resolve()
        for p in changed
        if p.startswith("Vulnology/") and p.endswith(".lean") and (ROOT / p).exists()
    }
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

    return sorted(mods), sorted(hit_cases)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", help="specific cases to verify (default: smoke suite)")
    parser.add_argument("--all", action="store_true", help="verify all registered proof and rejection cases")
    parser.add_argument("--all-source", action="store_true", help="verify all source-mapping and source-rejection cases")
    parser.add_argument("--base-corpus", action="store_true", help="verify offline math/transition-system/security/evidence corpus")
    parser.add_argument("--check-modules", nargs="*", metavar="MODULE", help="compile named modules via lake build (all if none given)")
    parser.add_argument("--check-inventory", action="store_true", help="check CWE coverage and View-1000/1003 parent proofs")
    parser.add_argument("--soundness", action="store_true", help="check Lean files for sorry/axiom/unsafe/orphans/duplicate ownership")
    parser.add_argument("--changed", metavar="REF", help="verify modules and cases changed since git REF")
    parser.add_argument("--shard", metavar="K/N", help="run shard K of N (1-indexed)")
    parser.add_argument("-j", "--jobs", type=int, default=1, help="parallel Lean workers (default: 1)")
    parser.add_argument("--lean", type=Path, help="path to lean binary outside PATH")
    parser.add_argument("--lake", type=Path, help="path to lake binary outside PATH")
    args = parser.parse_args()

    index = read_json(CWE / "index.json")
    proofs = read_json(CWE / index["cases"])
    rejections = read_json(ROOT / "tests" / "rejections.json")
    sources = read_json(CWE / index["source_mappings"]) if "source_mappings" in index else []
    source_rejections = read_json(ROOT / "tests" / "source-rejections.json")
    corpus = read_json(ROOT / "tests" / "fixtures" / "offline" / "base-corpus.json")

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

    lean, lake, base_env = resolve_toolchain(args.lean, args.lake)
    try:
        libdir = check_lean_version(lean, base_env)
    except (OSError, ValueError, subprocess.TimeoutExpired) as err:
        parser.error(str(err))

    lean_env = base_env.copy()
    lean_env["LEAN_PATH"] = f"{LAKE_OLEAN_DIR.resolve()}{os.pathsep}{libdir}"
    mods = index["modules"]

    with TemporaryDirectory(prefix="vulnology-") as tmp:
        base = Path(tmp).resolve()

        if args.changed:
            hit_mods, hit_cases = changed_targets(args.changed, index, case_files, cases)
            hit_mods, hit_cases = shard(hit_mods, args.shard), shard(hit_cases, args.shard)
            print(f"Changed since {args.changed}: {len(hit_mods)} module(s), {len(hit_cases)} case(s)", flush=True)
            if not hit_mods and not hit_cases:
                print("PASS no Lean modules or cases changed")
                return 0
            needed = sorted(
                {mods[m]["lean_module"] for m in hit_mods}
                | set(collect_needed_lean_modules([cases[n] for n in hit_cases], mods))
            )
            lake_build(lake, base_env, needed)
            for m in hit_mods:
                print(f"PASS module {m}", flush=True)
            if not hit_cases:
                print(f"{len(hit_mods)}/{len(hit_mods)} changed modules passed")
                return 0
            tasks = [
                (n, lambda n=n, i=i: verify_case(cases[n], mods, base / f"C{i}.lean", lean, lean_env))
                for i, n in enumerate(hit_cases)
            ]
            return run_tasks(tasks, args.jobs, "changed cases")

        if args.check_modules is not None:
            names = args.check_modules or sorted(mods)
            for m in names:
                if m not in mods:
                    parser.error(f"unknown module: {m}")
            names = shard(names, args.shard)
            targets = sorted({mods[m]["lean_module"] for m in names})
            lake_build(lake, base_env, targets)
            for m in names:
                print(f"PASS module {m}", flush=True)
            print(f"{len(names)}/{len(names)} modules passed")
            return 0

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

        needed = collect_needed_lean_modules([cases[n] for n in names], mods)
        lake_build(lake, base_env, needed)

        tasks = [
            (n, lambda n=n, i=i: verify_case(cases[n], mods, base / f"C{i}.lean", lean, lean_env))
            for i, n in enumerate(names)
        ]
        return run_tasks(tasks, args.jobs, "cases")


if __name__ == "__main__":
    sys.exit(main())
