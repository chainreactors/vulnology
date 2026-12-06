# Vulnology

A formal theory of software vulnerabilities in Lean. Vulnology expresses CWE weaknesses as predicates, proves when their conditions hold, and states the premises under which one weakness implies another.

- [`profiles/cwe/`](profiles/cwe/) contains the CWE definitions and [proofs](profiles/cwe/proofs.json). The [profile](profiles/cwe/profile.json) links them to CWE clauses, records the premises for classification theorems, and lists module dependencies. The [catalog](profiles/cwe/catalog.json) records the upstream CWE snapshot.
- [`theories/`](theories/) contains shared models and theorems for program behavior, state transitions, and software properties.

## Testing the formalization

Run with Python 3.10 or later and Lean 4.19.0 from the repository root.

```sh
python tests/check.py
python tests/check.py public-resource public-resource-overclaim
python tests/check.py --all
```

The default suite covers authorization, numeric bounds, null pointers, reference counts, and CWE classification. The full suite checks every registered proof and every [rejection case](tests/rejections.json). Pass `--lean path/to/lean` if the compiler is outside `PATH`. The runner assembles each model from its registered module dependencies. A rejection passes only when Lean reports a proof mismatch on the submitted proof, so a broken model or missing dependency fails the test.

The Lean sources come from `cairn-next/witness/` at commit `a5a144a04d93f689e1d8bfc67db683c9e4a9297b`. See [LICENSE](LICENSE).
