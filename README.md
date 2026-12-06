# Vulnology

English | [简体中文](README.zh-CN.md) · [ChainReactors Cyber](https://cyber.chainreactors.cn/) · [ChainReactors](https://www.chainreactors.ai)

> **A vulnerability is not an opinion. It is a theorem.**

**Vulnology** is a Lean 4 formal system that turns vulnerability analysis from subjective guesswork into machine-checked proof: given concrete code or runtime evidence, a compiler verifies whether a vulnerability actually holds—and rejects every unsupported claim.

> **Preview** — This release delivers the software vulnerability milestone first; active work is continuing across the broader vulnerability domain.

## Live on ChainReactors Cyber

This verification engine is **already live on the [ChainReactors Cyber platform](https://cyber.chainreactors.cn/)**. Raw evidence flows directly into Lean 4 CWE definitions—checked condition by condition, proven in the Lean kernel (and independently re-checked by `nanoda`), sealed as Q.E.D., and lifted up the CWE taxonomy chain:

![Vulnology formal vulnerability proof graph live on ChainReactors Cyber](assets/cyber-vulnology.gif)

## The calculus of weakness

Instead of pattern matching, Vulnology models systems by states, transitions, and invariants. In its core transition-system theory, a vulnerability is a finite execution that drives a system out of safety:

```lean
def Vulnerable {State Event : Type} (step : State → Event → State → Prop)
    (safe : State → Prop) (initial : State) : Prop :=
  ∃ events final, Runs step initial events final ∧ ¬ safe final
```

One reachable witness breaks the system; one proved invariant closes every finite future. [Transition system](Vulnology/Theories/TransitionSystem.lean)

Building on this core, **thousands of autonomous agents working in continuous relay** burned **nearly 100 billion tokens** to compile MITRE CWE 5.0 into machine-checked logic—**860** formalized weaknesses, **1,042** parent-classification theorems paired with counterexample boundaries where generalizations fail, and **12,186** source-bound cases across **20** languages and formats. Nothing enters the library without passing the Lean 4 kernel: zero `sorry`, zero custom axioms. [CWE formalization](Vulnology/CWE/)

## Built on a swamp: limits & epistemic boundary

> *"Science does not rest upon solid bedrock. The bold structure of its theories rises, as it were, above a swamp. It is like a building erected on piles. The piles are driven down from above into the swamp, but not down to any natural or 'given' base."*
> — Karl Popper, *The Logic of Scientific Discovery*

Cybersecurity is an **empirical discipline**, not pure mathematics—it has **no self-evident axioms**. Real hardware, kernels, networks, and human specifications never hand down absolute ground truth.

Vulnology therefore does **not** guarantee absolute correctness in the physical world, nor can it promise that a single observation captured every hidden runtime side effect. What it guarantees is **conditional soundness**: given cryptographically bound evidence and explicit premises, the logical chain **from evidence to vulnerability conclusion** is airtight. When reality diverges from a model, the proof exposes exactly which premise failed rather than hiding behind vague prose.

## Quick start

Install Lean via Elan with Python 3.10+. Running `lean` inside the checkout activates Lean 4.19.0 from the pinned toolchain. [Lean installation](https://lean-lang.org/install/) · [Pinned toolchain](lean-toolchain)

```sh
git clone https://github.com/chainreactors/vulnology.git
cd vulnology
lake build
lake exe vulnology selftest
python tests/check.py --check-inventory
python tests/check.py -j 8
```

## Verification & overclaim rejection

A formal system is only as honest as what it refuses to accept. Vulnology builds as a native Lake package (`lake build`) and ships a native Lean 4 verifier (`lake exe vulnology verify` / `serve`) that validates source SHA-256 digests and byte spans, constructs typed kernel terms directly, invokes the Lean 4 kernel in-process, lifts proven findings to parent CWEs, and audits kernel axioms. The test harness compiles CWE modules via Lake and enforces exact kernel axiom footprints on every proof (`--lean path/to/lean` to override `PATH`, `-j N` for parallelism). [Test runner](tests/check.py)

Every positive check is paired with an overclaim rejection: `public-resource` proves proper authorization, while `public-resource-overclaim` passes only when Lean rejects the forged claim of missing authorization; mutating a single guard byte in `mapped-mutated-source-overclaim` likewise breaks the proof. [Proof cases](vulnlib/cwe/proofs.json) · [Rejection cases](tests/rejections.json)

```sh
python tests/check.py public-resource public-resource-overclaim
python tests/check.py mapped-lookup-source mapped-mutated-source-overclaim
```

Additional modes:

```sh
python tests/check.py --check-inventory        # Verify CWE coverage & View-1000/1003 parent proofs
python tests/check.py --base-corpus -j 8       # Run offline math, transition-system, security & evidence fixtures
python tests/check.py --all -j 8               # Check all registered proof and rejection cases
python tests/check.py --all-source -j 8        # Check all source-mapping and source-rejection cases
python tests/check.py --check-modules -j 8     # Compile registered Lean modules
```

## Repository layout

- [`Vulnology/Core/`](Vulnology/Core/) — Core verification primitives (`DecidableWeakness`, kernel axiom audit, native SHA-256).
- [`Vulnology/Adapters/`](Vulnology/Adapters/) & [`Vulnology/Runner/`](Vulnology/Runner/) — Direct typed-evidence CWE adapters and the native Lean 4 in-process kernel verifier (`lake exe vulnology`).
- [`Vulnology/Theories/`](Vulnology/Theories/) — Reusable Lean theories (transition systems, observations, material decoding, provenance, specifications).
- [`Vulnology/CWE/`](Vulnology/CWE/) — Native Lake CWE 5.0 formalization modules; metadata & catalogs under [`vulnlib/cwe/`](vulnlib/cwe/) ([Index](vulnlib/cwe/index.json) · [Catalog snapshot](vulnlib/cwe/catalog.json) · [Source mappings](vulnlib/cwe/source-mappings.json)).
- [`tests/`](tests/) — Test harness, [Rejection cases](tests/rejections.json), [Source rejections](tests/source-rejections.json), and [Fixtures](tests/fixtures/).

## Contributing

Place domain-independent models in `Vulnology/Theories/`, CWE definitions or classification theorems in `Vulnology/CWE/`, and direct-evidence adapters in `Vulnology/Adapters/`. Register new modules in the index and pair every premise-sensitive theorem with a boundary counterexample.

## License and provenance

Developed by [ChainReactors](https://www.chainreactors.ai) and licensed under MIT ([License](LICENSE)). The catalog snapshot pins upstream MITRE CWE 5.0 ([CWE catalog](vulnlib/cwe/catalog.json)).
