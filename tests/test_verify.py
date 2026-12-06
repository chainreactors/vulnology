"""End-to-end test suite for the native Lean 4 `vulnology` verifier binary."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def find_binary(explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit.resolve(strict=True)
    for name in ("vulnology.exe", "vulnology"):
        cand = ROOT / ".lake" / "build" / "bin" / name
        if cand.exists():
            return cand
    raise FileNotFoundError("native vulnology binary not found; run `lake build` first")


def build_cases() -> list[tuple[str, dict, str, list[str] | None]]:
    http_src = ROOT / "tests/fixtures/source/http-query-handler.py"
    http_sha = sha256_file(http_src)
    http_bytes = http_src.read_bytes()

    return [
        # 1. Access Control (CWE-862 / 863 / 285 / 284)
        (
            "cwe862-fail-open-lifts-285-and-284",
            {
                "cwe": "CWE-862",
                "evidence": {
                    "in_scope": True, "required": True, "intended": False,
                    "specified": False, "effective": True, "check": None,
                },
            },
            "proved",
            ["CWE-285", "CWE-284"],
        ),
        (
            "cwe862-fail-closed-lifts-285-only",
            {
                "cwe": "CWE-862",
                "evidence": {
                    "in_scope": True, "required": True, "intended": False,
                    "specified": False, "effective": False, "check": None,
                },
            },
            "proved",
            ["CWE-285"],
        ),
        (
            "cwe862-public-resource-refuted",
            {
                "cwe": "CWE-862",
                "evidence": {
                    "in_scope": True, "required": False, "intended": True,
                    "specified": True, "effective": True, "check": None,
                },
            },
            "refuted",
            [],
        ),
        (
            "cwe862-forged-safe-overclaim-rejected",
            {
                "cwe": "CWE-862",
                "expect": "safe",
                "evidence": {
                    "in_scope": True, "required": True, "intended": False,
                    "specified": False, "effective": True, "check": None,
                },
            },
            "overclaim_rejected",
            None,
        ),
        (
            "cwe863-incorrect-allow-lifts-285-and-284",
            {
                "cwe": "CWE-863",
                "evidence": {
                    "in_scope": True, "required": True, "intended": False,
                    "specified": False, "effective": True, "check": True,
                },
            },
            "proved",
            ["CWE-285", "CWE-284"],
        ),
        (
            "cwe863-incorrect-deny-lifts-285-only",
            {
                "cwe": "CWE-863",
                "evidence": {
                    "in_scope": True, "required": True, "intended": True,
                    "specified": True, "effective": False, "check": False,
                },
            },
            "proved",
            ["CWE-285"],
        ),
        # 2. Buffer Bounds (CWE-125 / 787 / 119)
        (
            "cwe125-oob-read-upper-lifts-119",
            {
                "cwe": "CWE-125",
                "evidence": {"in_scope": True, "extent": 16, "offset": 16, "op": "read"},
            },
            "proved",
            ["CWE-119"],
        ),
        (
            "cwe787-oob-write-negative-lifts-119",
            {
                "cwe": "CWE-787",
                "evidence": {"in_scope": True, "extent": 16, "offset": -1, "op": "write"},
            },
            "proved",
            ["CWE-119"],
        ),
        (
            "cwe125-in-bounds-read-refuted",
            {
                "cwe": "CWE-125",
                "evidence": {"in_scope": True, "extent": 16, "offset": 15, "op": "read"},
            },
            "refuted",
            [],
        ),
        # 3. SQL Injection (CWE-89 -> 943 -> 74 -> 138)
        (
            "cwe89-sqli-lifts-943-74-138",
            {
                "cwe": "CWE-89",
                "evidence": {
                    "in_scope": True, "received": True, "externally_influenced": True,
                    "constructed": True, "contains_special_element": True,
                    "accesses_data_store": True, "is_sql": True,
                    "preserves_intended_meaning": False,
                },
            },
            "proved",
            ["CWE-943", "CWE-74", "CWE-138"],
        ),
        (
            "cwe89-parameterized-query-refuted",
            {
                "cwe": "CWE-89",
                "evidence": {
                    "in_scope": True, "received": True, "externally_influenced": True,
                    "constructed": True, "contains_special_element": True,
                    "accesses_data_store": True, "is_sql": True,
                    "preserves_intended_meaning": True,
                },
            },
            "refuted",
            [],
        ),
        # 4. Command Injection (CWE-78 -> 77 -> 74 -> 138)
        (
            "cwe78-os-cmd-inj-lifts-77-74-138",
            {
                "cwe": "CWE-78",
                "evidence": {
                    "in_scope": True, "received": True, "externally_influenced": True,
                    "constructed": True, "contains_special_element": True,
                    "is_os_command": True, "preserves_intended_meaning": False,
                },
            },
            "proved",
            ["CWE-77", "CWE-74", "CWE-138"],
        ),
        (
            "cwe78-non-os-command-refuted",
            {
                "cwe": "CWE-78",
                "evidence": {
                    "in_scope": True, "received": True, "externally_influenced": True,
                    "constructed": True, "contains_special_element": True,
                    "is_os_command": False, "preserves_intended_meaning": False,
                },
            },
            "refuted",
            [],
        ),
        # 5. Numeric Overflow & Underflow (CWE-190 / 191 -> 682)
        (
            "cwe190-u8-overflow-consumed-lifts-682",
            {
                "cwe": "CWE-190",
                "evidence": {
                    "in_scope": True, "lower": 0, "upper": 255,
                    "exact": 256, "produced": 0,
                    "approved_result": False, "consumed_for_security": True,
                },
            },
            "proved",
            ["CWE-682"],
        ),
        (
            "cwe190-unconsumed-overflow-no-682-lift",
            {
                "cwe": "CWE-190",
                "evidence": {
                    "in_scope": True, "lower": 0, "upper": 255,
                    "exact": 256, "produced": 0,
                    "approved_result": False, "consumed_for_security": False,
                },
            },
            "proved",
            [],
        ),
        (
            "cwe191-u8-underflow-consumed-lifts-682",
            {
                "cwe": "CWE-191",
                "evidence": {
                    "in_scope": True, "lower": 0, "upper": 255,
                    "left": 0, "right": 1, "produced": 255,
                    "approved_result": False, "consumed_for_security": True,
                },
            },
            "proved",
            ["CWE-682"],
        ),
        (
            "cwe191-approved-modular-wrap-refuted",
            {
                "cwe": "CWE-191",
                "evidence": {
                    "in_scope": True, "lower": 0, "upper": 255,
                    "left": 0, "right": 1, "produced": 255,
                    "approved_result": True, "consumed_for_security": True,
                },
            },
            "refuted",
            [],
        ),
        # 6. Path Traversal (CWE-23 / 36 -> 22 -> 706)
        (
            "cwe23-relative-traversal-used-lifts-22-and-706",
            {
                "cwe": "CWE-23",
                "evidence": {
                    "in_scope": True, "supplied": True, "externally_constructed": True,
                    "special_resolution": True, "resolves": True, "beneath_root": False,
                    "parent_traversal": True, "base_redirection": False, "used_resource": True,
                },
            },
            "proved",
            ["CWE-22", "CWE-706"],
        ),
        (
            "cwe36-absolute-traversal-unused-lifts-22-only",
            {
                "cwe": "CWE-36",
                "evidence": {
                    "in_scope": True, "supplied": True, "externally_constructed": True,
                    "special_resolution": True, "resolves": True, "beneath_root": False,
                    "parent_traversal": False, "base_redirection": True, "used_resource": False,
                },
            },
            "proved",
            ["CWE-22"],
        ),
        (
            "cwe22-confined-path-safe",
            {
                "cwe": "CWE-22",
                "expect": "safe",
                "evidence": {
                    "in_scope": True, "supplied": True, "externally_constructed": True,
                    "special_resolution": True, "resolves": True, "beneath_root": True,
                    "parent_traversal": False, "base_redirection": False, "used_resource": True,
                },
            },
            "safe",
            [],
        ),
        # 7. HTTP Sensitive Query String + Native Lean SHA-256 Source Binding (CWE-598)
        (
            "cwe598-http-sensitive-query-with-source-binding",
            {
                "cwe": "CWE-598",
                "sources": [
                    {
                        "id": "handler",
                        "path": "tests/fixtures/source/http-query-handler.py",
                        "sha256": http_sha,
                        "start_byte": 0,
                        "end_byte": len(http_bytes),
                        "fragment_sha256": http_sha,
                    }
                ],
                "evidence": {
                    "method": "GET",
                    "units": ["view", "short", "SEAL 01"],
                    "sensitive": ["SEAL 01"],
                },
            },
            "proved",
            [],
        ),
        (
            "cwe598-tampered-source-digest-rejected-natively",
            {
                "cwe": "CWE-598",
                "sources": [
                    {
                        "id": "handler",
                        "path": "tests/fixtures/source/http-query-handler.py",
                        "sha256": "0" * 64,
                        "start_byte": 0,
                        "end_byte": len(http_bytes),
                    }
                ],
                "evidence": {
                    "method": "GET",
                    "units": ["view", "SEAL 01"],
                    "sensitive": ["SEAL 01"],
                },
            },
            "rejected",
            None,
        ),
        (
            "cwe598-nonsensitive-query-refuted",
            {
                "cwe": "CWE-598",
                "evidence": {
                    "method": "GET",
                    "units": ["view", "short"],
                    "sensitive": ["SEAL 01"],
                },
            },
            "refuted",
            [],
        ),
    ]


def run_suite(binary: Path) -> int:
    cases = build_cases()
    t0 = time.perf_counter()

    # Run all cases through the native persistent `serve` JSONL daemon (1 kernel env load)
    lines_in = "\n".join(json.dumps(payload, ensure_ascii=False) for _, payload, _, _ in cases) + "\n"
    proc = subprocess.run(
        [str(binary), "serve", "--base-dir", str(ROOT)],
        cwd=ROOT,
        input=lines_in,
        capture_output=True,
        encoding="utf-8",
        timeout=60,
    )
    total_ms = (time.perf_counter() - t0) * 1000.0
    if proc.returncode != 0:
        print(f"FAIL native serve exited {proc.returncode}:\n{proc.stderr}", file=sys.stderr)
        return 1

    out_lines = [l for l in proc.stdout.splitlines() if l.strip()]
    if len(out_lines) != len(cases):
        print(f"FAIL expected {len(cases)} JSONL verdicts, got {len(out_lines)}", file=sys.stderr)
        return 1

    fails = 0
    kernel_ms_sum = 0.0
    for (name, _payload, want_verdict, want_lifts), raw_out in zip(cases, out_lines):
        res = json.loads(raw_out)
        kernel_ms_sum += float(res.get("elapsed_ms", 0.0))
        ok = res.get("verdict") == want_verdict and (
            want_lifts is None or res.get("lifted_parents") == want_lifts
        )
        if ok:
            print(
                f"PASS {name} ({res['verdict']}, lifts={res.get('lifted_parents', [])}, "
                f"axioms={res.get('axioms', [])}, {res.get('elapsed_ms')} ms)"
            )
        else:
            print(f"FAIL {name}: expected verdict={want_verdict} lifts={want_lifts}, got {res}", file=sys.stderr)
            fails += 1

    # Also verify single-shot CLI `verify` mode works end-to-end
    single = subprocess.run(
        [str(binary), "verify", "--base-dir", str(ROOT)],
        cwd=ROOT,
        input=json.dumps(cases[0][1]),
        capture_output=True,
        encoding="utf-8",
        timeout=60,
    )
    if single.returncode != 0 or json.loads(single.stdout).get("verdict") != "proved":
        print(f"FAIL single-shot CLI verify: rc={single.returncode} out={single.stdout} err={single.stderr}", file=sys.stderr)
        fails += 1
    else:
        print("PASS single-shot CLI verify")

    print(
        f"{len(cases) - fails}/{len(cases)} native kernel cases passed "
        f"(total serve wall={total_ms:.1f} ms, kernel sum={kernel_ms_sum:.1f} ms, "
        f"avg={kernel_ms_sum / len(cases):.2f} ms/case)"
    )
    return int(fails > 0)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="path to native vulnology binary")
    args = parser.parse_args()
    return run_suite(find_binary(args.bin))


if __name__ == "__main__":
    sys.exit(main())
