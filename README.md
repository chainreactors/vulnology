# Vulnology

Vulnology is a formal system for reasoning about software vulnerabilities in Lean. It provides reusable models of program behavior, predicates that define when a weakness holds, and theorems that connect those definitions to their consequences.

## Formal system

Start with the behavior and the property at issue. For example, the transition-system model defines a vulnerability as a finite execution that reaches a state where the safety predicate fails.

```lean
def Vulnerable {State Event : Type} (step : State → Event → State → Prop)
    (safe : State → Prop) (initial : State) : Prop :=
  ∃ events final, Runs step initial events final ∧ ¬ safe final
```

The corresponding theorem proves that a system whose initial state is safe and whose steps preserve safety has no such execution. Lean checks this conclusion from the model and the stated premises. Applying it to concrete software also requires showing how the relevant implementation or observations fit the model. [Transition system](theories/transition-system.lean)

The CWE library is one application of the formal system. Its classification theorems state which premises let a specific weakness imply a broader one. [CWE formalization](cwe/)

## Quick start

Install Lean with Elan and use Python 3.10 or later. Elan selects Lean 4.19.0 from the toolchain file when you run `lean` in the checkout. [Lean installation](https://lean-lang.org/install/) · [Pinned toolchain](lean-toolchain)

```sh
git clone https://github.com/chainreactors/vulnology.git
cd vulnology
lean theories/transition-system.lean
python tests/check.py
```

## Proof tests

The test runner assembles each model from its registered Lean sources and checks its proof in a fresh compiler invocation. The default suite covers authorization, integer bounds, null pointers, reference counts, and classification theorems. Pass `--lean path/to/lean` to select a compiler outside `PATH`. [Test runner](tests/check.py)

The `public-resource` case proves the absence of improper authorization. Its paired `public-resource-overclaim` case asks for a proof of missing authorization in the same model and passes when Lean reports a mismatch in the submitted proof. [Proof cases](cwe/proofs.json) · [Rejection cases](tests/rejections.json)

```sh
python tests/check.py public-resource public-resource-overclaim
```

Run every registered proof and rejection case with `--all`. Each case starts a separate Lean process.

```sh
python tests/check.py --all
```

## Repository layout

- Shared Lean models for finite executions, observations, and specifications. [`theories/`](theories/)
- The CWE 5.0 library. Its index connects catalog clauses to Lean predicates and proof cases and records module dependencies. [`cwe/index.json`](cwe/index.json) · [Catalog snapshot](cwe/catalog.json)
- Test runner and cases that exercise the rejection of invalid proofs. [`tests/`](tests/)

## Contributing

Put reusable models and lemmas in `theories/` and CWE-specific definitions in `cwe/`. For a new CWE model, register its sources and dependencies in the index and add a focused proof case. When a premise matters to the conclusion, a paired boundary case can show what follows when that premise changes.

## License and provenance

Vulnology's code is licensed under MIT. The initial Lean sources were extracted from Witness (`cairn-next/witness/`, commit `a5a144a04d93f689e1d8bfc67db683c9e4a9297b`). The catalog snapshot records the upstream MITRE CWE release. [License](LICENSE) · [CWE catalog](cwe/catalog.json)
