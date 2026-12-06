# Vulnology

A formal system for reasoning about software vulnerabilities in Lean.

## Formal system

Vulnology models program behavior through observations, state transitions, and software properties. A weakness is a predicate over that behavior. Definitions give its conditions, and theorems establish what follows from those conditions, including when a narrower weakness implies a more general one. The shared models and theorems live in [`theories/`](theories/).

The [`cwe/`](cwe/) library applies these theories to the Common Weakness Enumeration. It contains Lean definitions, [proofs](cwe/proofs.json), and a [catalog snapshot](cwe/catalog.json). Its [index](cwe/index.json) connects CWE clauses to definitions and proof cases and records module dependencies.

## Testing the formalization

Run with Python 3.10 or later and Lean 4.19.0 from the repository root.

```sh
python tests/check.py
python tests/check.py public-resource public-resource-overclaim
python tests/check.py --all
```

The default suite covers authorization, numeric bounds, null pointers, reference counts, and CWE classification. The full suite checks every registered proof and every [rejection case](tests/rejections.json). Pass `--lean path/to/lean` if the compiler is outside `PATH`. The runner assembles each model from its registered module dependencies. A rejection passes only when Lean reports a proof mismatch on the submitted proof, so a broken model or missing dependency fails the test.

The Lean sources come from `cairn-next/witness/` at commit `a5a144a04d93f689e1d8bfc67db683c9e4a9297b`. See [LICENSE](LICENSE).
