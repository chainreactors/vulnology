# Vulnology

English | [简体中文](README.zh-CN.md) · [ChainReactors Cyber](https://cyber.chainreactors.cn/) · [ChainReactors](https://www.chainreactors.ai)

> **A vulnerability is not an opinion. It is a theorem.**
>
> **Preview** — This initial preview ships the **software vulnerability** formalization first. Vulnology is built for the entire vulnerability domain, and active work is continuing to expand coverage beyond software.

Vulnology is a formal system in Lean 4 by [ChainReactors](https://www.chainreactors.ai) that replaces security prose and heuristic guesswork with kernel-checked proof. Built through a relentless relay of **thousands of autonomous agents** burning **nearly 100 billion tokens**, it compiles human-written vulnerability taxonomies into unforgiving machine logic—every weakness an exact predicate over system behavior, every classification edge a proved implication paired with the boundary where it breaks, every claim over real artifacts bound to exact bytes and adjudicated by the Lean kernel.

## Live on ChainReactors Cyber

Vulnology's formal vulnerability verification engine is **already live on the [ChainReactors Cyber platform](https://cyber.chainreactors.cn/)**. Raw evidence flows directly into Lean 4 CWE definitions—checked condition by condition, proven as a kernel-verified theorem (independently re-checked by `nanoda`), sealed as Q.E.D., and lifted up the CWE taxonomy chain:

![Vulnology formal vulnerability proof graph live on ChainReactors Cyber](assets/cyber-vulnology.gif)

## Forged at scale: ~100B tokens, thousands of agents in relay

Formalizing an entire vulnerability universe by hand was thought intractable. Vulnology was forged by **thousands of agents running in continuous relay** across **nearly 100B tokens**—proposing models, proving parent-child implications, constructing counterexample boundaries, binding real-world artifacts, and letting the Lean 4 kernel ruthlessly reject every gap, overclaim, or shortcut. Nothing enters the library without passing the kernel: zero `sorry`, zero custom axioms.

## The calculus of weakness

Security reasoning starts from state, transition, and invariant—never from surface pattern matching. In the transition-system core, a vulnerability is a concrete finite execution that drives a system out of safety:

```lean
def Vulnerable {State Event : Type} (step : State → Event → State → Prop)
    (safe : State → Prop) (initial : State) : Prop :=
  ∃ events final, Runs step initial events final ∧ ¬ safe final
```

One reachable witness shatters the system; one proved invariant closes every finite future. Bridging that proof to a concrete system requires an explicit refinement or source-bound obligation—no unstated assumptions, no hand-waving. [Transition system](vulnlib/theories/transition-system.lean)

MITRE CWE 5.0 is usually read as a prose encyclopedia. As its first preview milestone, Vulnology compiles the entire software vulnerability surface—and **860** formalized weaknesses in total—into machine-checked logic: **1,042** parent-classification theorems across CWE hierarchy views paired with explicit separation boundaries where generalizations fail, and **12,186** source-bound cases spanning **20** languages and formats. Work is actively continuing to push the same kernel-checked rigor across the remaining vulnerability domains. [CWE formalization](vulnlib/cwe/)

## Built on a swamp: limits & epistemic boundary

> *"Science does not rest upon solid bedrock. The bold structure of its theories rises, as it were, above a swamp. It is like a building erected on piles. The piles are driven down from above into the swamp, but not down to any natural or 'given' base."*
> — Karl Popper, *The Logic of Scientific Discovery*

Cybersecurity is an **empirical discipline**, not pure mathematics—it has **no self-evident axioms**. Real hardware, kernels, networks, and human specifications do not hand down absolute ground truth.

Vulnology does **not** guarantee absolute correctness in the physical world, nor can any formal kernel promise that an observation captured every hidden runtime side effect. What Lean 4 guarantees is **conditional soundness**: given cryptographically bound evidence and explicit premises, the logical derivation **from evidence to vulnerability conclusion** is airtight—every step checked, every assumption forced into the open, every unsupported leap rejected. When reality diverges from a model, the proof exposes exactly which pile gave way instead of hiding behind vague prose.

## Quick start

Install Lean via Elan with Python 3.10+. Running `lean` inside the repository automatically activates Lean 4.19.0 from the pinned toolchain. [Lean installation](https://lean-lang.org/install/) · [Pinned toolchain](lean-toolchain)

```sh
git clone https://github.com/chainreactors/vulnology.git
cd vulnology
lean vulnlib/theories/transition-system.lean
python tests/check.py --check-inventory
python tests/check.py -j 8
```

## Proof tests & overclaim rejection

A formal system is only as honest as what it refuses to accept. The test runner precompiles `CWE.Material` and `CWE.Provenance`, assembles each theory from its declared dependency graph, verifies SHA-256 digests and exact byte spans for source-bound cases, and checks every proof in a clean Lean compiler process. Pass `--lean path/to/lean` to target a compiler outside `PATH`, and `-j N` to run in parallel. [Test runner](tests/check.py)

The default smoke suite tests both sides of the line: `public-resource` proves the absence of improper authorization, while `public-resource-overclaim` passes only when Lean rejects the forged claim of missing authorization. The same discipline governs concrete artifacts—mutating a single guard byte in `mapped-mutated-source-overclaim` breaks the proof. [Proof cases](vulnlib/cwe/proofs.json) · [Rejection cases](tests/rejections.json)

```sh
python tests/check.py public-resource public-resource-overclaim
python tests/check.py mapped-lookup-source mapped-mutated-source-overclaim
```

Additional verification modes:

```sh
python tests/check.py --check-inventory        # Verify CWE coverage & View-1000/1003 parent proofs
python tests/check.py --base-corpus -j 8       # Run offline math, transition-system, security & evidence fixtures
python tests/check.py --all -j 8               # Check every registered proof and rejection case
python tests/check.py --all-source -j 8        # Check every registered source-mapping and source-rejection case
python tests/check.py --check-modules -j 8     # Compile registered Lean modules
```

## Repository layout

- Reusable Lean theories for transition systems, observation semantics, material decoding, provenance attributes, and specifications: [`vulnlib/theories/`](vulnlib/theories/)
- The formal CWE 5.0 library linking catalog clauses to Lean predicates, parent-classification theorems, module dependencies, and source-bound mappings: [`vulnlib/cwe/`](vulnlib/cwe/) · [Index](vulnlib/cwe/index.json) · [Catalog snapshot](vulnlib/cwe/catalog.json) · [Source mappings](vulnlib/cwe/source-mappings.json)
- Verification harness, overclaim-rejection suites, and real-source fixtures across 20 languages and formats: [`tests/`](tests/) · [Rejection cases](tests/rejections.json) · [Source rejections](tests/source-rejections.json) · [Fixtures](tests/fixtures/)

## Contributing

Place domain-independent models and lemmas in `vulnlib/theories/` and CWE-specific definitions or classification theorems in `vulnlib/cwe/`. Register every new model and its dependencies in the index, and pair every premise-sensitive implication with a boundary witness proving what fails when that premise is dropped.

## License and provenance

Vulnology's code is licensed under MIT. The catalog snapshot pins the upstream MITRE CWE 5.0 release. [License](LICENSE) · [CWE catalog](vulnlib/cwe/catalog.json)
