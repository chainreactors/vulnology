# Vulnology

English | [简体中文](README.zh-CN.md)

Vulnology is a formal system for reasoning about software vulnerabilities in Lean. It provides reusable models of program behavior, predicates that define when a weakness holds, and theorems that connect those definitions to their consequences.

## Formal system

Start with the behavior and the property at issue. For example, the transition-system model defines a vulnerability as a finite execution that reaches a state where the safety predicate fails.

```lean
def Vulnerable {State Event : Type} (step : State → Event → State → Prop)
    (safe : State → Prop) (initial : State) : Prop :=
  ∃ events final, Runs step initial events final ∧ ¬ safe final
```

The corresponding theorem proves that a system whose initial state is safe and whose steps preserve safety has no such execution. Lean checks this conclusion from the model and the stated premises. Applying it to concrete software also requires showing how the relevant implementation or observations fit the model. [Transition system](vulnlib/theories/transition-system.lean)

The CWE library is one application of the formal system. It formalizes all 844 active software weaknesses in MITRE CWE 5.0 (excluding Hardware Design View-1194 and deprecated entries), together with View-1000 and View-1003 child-to-parent classification theorems, separation boundaries, and source-bound verification cases across 20 source languages and formats. [CWE formalization](vulnlib/cwe/)

## Quick start

Install Lean with Elan and use Python 3.10 or later. Elan selects Lean 4.19.0 from the toolchain file when you run `lean` in the checkout. [Lean installation](https://lean-lang.org/install/) · [Pinned toolchain](lean-toolchain)

```sh
git clone https://github.com/chainreactors/vulnology.git
cd vulnology
lean vulnlib/theories/transition-system.lean
python tests/check.py --check-inventory
python tests/check.py -j 8
```

## Proof tests

The test runner precompiles `CWE.Material` and `CWE.Provenance`, assembles each model from its registered Lean sources, verifies source digests and byte spans for source-bound cases, and checks each proof in a fresh Lean compiler invocation. Pass `--lean path/to/lean` to select a compiler outside `PATH` and `-j N` to run cases in parallel. [Test runner](tests/check.py)

The default smoke suite covers authorization, integer bounds, null pointers, reference counts, classification boundaries, and source-bound cases. For example, `public-resource` proves the absence of improper authorization while `public-resource-overclaim` passes only when Lean rejects the submitted proof of missing authorization. [Proof cases](vulnlib/cwe/proofs.json) · [Rejection cases](tests/rejections.json)

```sh
python tests/check.py public-resource public-resource-overclaim
python tests/check.py mapped-lookup-source mapped-mutated-source-overclaim
```

Additional test modes:

```sh
python tests/check.py --check-inventory        # Check software CWE coverage & View-1000/1003 parent proofs
python tests/check.py --base-corpus -j 8       # Run offline math, transition-system, security & evidence fixtures
python tests/check.py --all -j 8               # Check every registered proof and rejection case
python tests/check.py --all-source -j 8        # Check every registered source-mapping and source-rejection case
python tests/check.py --check-modules -j 8     # Compile registered Lean modules
```

## Repository layout

- Shared Lean models for finite executions, observations, material decoding, provenance attributes, and specifications. [`vulnlib/theories/`](vulnlib/theories/)
- The CWE 5.0 library. Its index connects catalog clauses to Lean predicates, parent-proof theorems, module dependencies, and source-bound mappings. [`vulnlib/cwe/`](vulnlib/cwe/) · [Index](vulnlib/cwe/index.json) · [Catalog snapshot](vulnlib/cwe/catalog.json) · [Source mappings](vulnlib/cwe/source-mappings.json)
- Test runner, proof-rejection suites, and real-source fixtures. [`tests/`](tests/) · [Rejection cases](tests/rejections.json) · [Source rejections](tests/source-rejections.json) · [Fixtures](tests/fixtures/)

## Contributing

Put reusable models and lemmas in `vulnlib/theories/` and CWE-specific definitions in `vulnlib/cwe/`. For a new CWE model, register its sources and dependencies in the index and add focused proof and boundary cases. When a premise matters to the conclusion, pair each transfer theorem with a boundary case showing what happens when that premise fails.

## License and provenance

Vulnology's code is licensed under MIT. The catalog snapshot records the upstream MITRE CWE 5.0 release. [License](LICENSE) · [CWE catalog](vulnlib/cwe/catalog.json)
