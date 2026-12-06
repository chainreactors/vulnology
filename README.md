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

One reachable witness breaks the system; one proved invariant closes every finite future. [Transition system](vulnlib/theories/transition-system.lean)

Building on this core, **thousands of autonomous agents working in continuous relay** burned **nearly 100 billion tokens** to compile MITRE CWE 5.0 into machine-checked logic—**860** formalized weaknesses, **1,042** parent-classification theorems paired with counterexample boundaries where generalizations fail, and **12,186** source-bound cases across **20** languages and formats. Nothing enters the library without passing the Lean 4 kernel: zero `sorry`, zero custom axioms. [CWE formalization](vulnlib/cwe/)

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
lean vulnlib/theories/transition-system.lean
python tests/check.py --check-inventory
python tests/check.py -j 8
```

## Verification & overclaim rejection

A formal system is only as honest as what it refuses to accept. The test runner precompiles `CWE.Material` and `CWE.Provenance`, assembles each module from its dependency graph, checks SHA-256 digests and exact byte spans for source-bound cases, and runs every proof in a fresh Lean process (`--lean path/to/lean` to override `PATH`, `-j N` for parallelism). [Test runner](tests/check.py)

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

- [`vulnlib/theories/`](vulnlib/theories/) — Reusable Lean theories (transition systems, observations, material decoding, provenance, specifications).
- [`vulnlib/cwe/`](vulnlib/cwe/) — Formal CWE 5.0 library: [Index](vulnlib/cwe/index.json) · [Catalog snapshot](vulnlib/cwe/catalog.json) · [Source mappings](vulnlib/cwe/source-mappings.json).
- [`tests/`](tests/) — Test harness, [Rejection cases](tests/rejections.json), [Source rejections](tests/source-rejections.json), and [Fixtures](tests/fixtures/).

## Contributing

Place domain-independent models in `vulnlib/theories/` and CWE definitions or classification theorems in `vulnlib/cwe/`. Register new modules in the index and pair every premise-sensitive theorem with a boundary counterexample.

## License and provenance

Developed by [ChainReactors](https://www.chainreactors.ai) and licensed under MIT ([License](LICENSE)). The catalog snapshot pins upstream MITRE CWE 5.0 ([CWE catalog](vulnlib/cwe/catalog.json)).
