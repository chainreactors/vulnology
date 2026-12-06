# Vulnology

English | [简体中文](README.zh-CN.md) · [ChainReactors Cyber](https://cyber.chainreactors.cn/) · [ChainReactors](https://www.chainreactors.ai)

> *"Science does not rest upon solid bedrock. The bold structure of its theories rises, as it were, above a swamp. It is like a building erected on piles. The piles are driven down from above into the swamp, but not down to any natural or 'given' base."*
> — Karl Popper, *The Logic of Scientific Discovery*

> **A vulnerability is not an opinion. It is a theorem.**

**Vulnology** is a native Lean 4 formal system that turns vulnerability analysis from subjective guesswork into machine-checked proof: given concrete code or runtime evidence, the Lean 4 kernel verifies whether a vulnerability actually holds—and rejects every unsupported claim.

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

Building on this core, **thousands of autonomous agents working in continuous relay** burned **nearly 100 billion tokens** to compile MITRE CWE 5.0 into machine-checked logic—**860** formalized weaknesses (covering all **844/844** software CWEs across View-1000 & View-1003), **1,042** parent-classification theorems paired with counterexample boundaries where generalizations fail, and **10,115** native Lean 4 proof, rejection, and corpus tests. Nothing enters the library without passing the Lean 4 kernel: zero `sorry`, zero custom axioms. [CWE formalization](Vulnology/CWE/)

## Built on a swamp: limits & epistemic boundary

Cybersecurity is an **empirical discipline**, not pure mathematics—it has **no self-evident axioms**. Real hardware, kernels, networks, and human specifications never hand down absolute ground truth.

Vulnology therefore does **not** guarantee absolute correctness in the physical world, nor can it promise that a single observation captured every hidden runtime side effect. What it guarantees is **conditional soundness**: given cryptographically bound evidence and explicit premises, the logical chain **from evidence to vulnerability conclusion** is airtight. When reality diverges from a model, the proof exposes exactly which premise failed rather than hiding behind vague prose.

## Quick start

Install Lean via Elan; running `lake` inside the checkout automatically activates Lean 4.19.0 from the pinned toolchain—no Python or external build wrapper required. [Lean installation](https://lean-lang.org/install/) · [Pinned toolchain](lean-toolchain)

```sh
git clone https://github.com/chainreactors/vulnology.git
cd vulnology
lake build       # Build the native verifier executable (default target)
lake test        # Compile Smoke/Corpus & run SHA-256 + 50 kernel cases
lake lint        # Audit soundness (sorry/axiom/unsafe), kernel axioms & CWE inventory
```

Run the in-process Lean 4 kernel verifier via `lake exe`:

```sh
lake exe vulnology list                          # List supported CWEs, modes & parent lifts
lake exe vulnology verify evidence.json          # Verify a JSON claim (or read from stdin)
lake exe vulnology serve < requests.jsonl        # Persistent JSONL server (loads .olean once)
```

Example:

```sh
echo '{"cwe":"CWE-862","evidence":{"in_scope":true,"required":true,"intended":false,"specified":false,"effective":true,"check":null}}' \
  | lake exe vulnology verify
# -> verdict: "proved", lifted_parents: ["CWE-285", "CWE-284"]
```

Use as a Lake dependency in another Lean 4 project (`lakefile.toml`):

```toml
[[require]]
name = "vulnology"
git = "https://github.com/chainreactors/vulnology.git"
rev = "main"
```

## Verification & overclaim rejection

A formal system is only as honest as what it refuses to accept. Vulnology is organized purely with Lean 4's official **Lake** build system ([`lakefile.toml`](lakefile.toml)):

- **`lake exe vulnology`**: in-process Lean 4 kernel verifier (`verify`, `serve`, `list`; supports `--base-dir` for SHA-256 & byte-span source binding)—encodes structured evidence directly into typed kernel expressions across 12 CWE adapter families (including `TransitionSystem.Runs` race/TOCTOU and UAF/Double-Free trace witnesses), submits theorems to the Lean 4 C++ kernel, lifts proven findings to parent CWEs, and audits kernel axioms.
- **`lake test`**: Lake's native test driver ([`VulnologyTests/Main.lean`](VulnologyTests/Main.lean))—compiles [`VulnologyTests/Corpus.lean`](VulnologyTests/Corpus.lean) and [`VulnologyTests/Smoke.lean`](VulnologyTests/Smoke.lean) (positive theorems and `expect_proof_error` overclaim rejections) and executes SHA-256 vectors plus all 50 end-to-end direct-evidence kernel verification cases.
- **`lake lint`**: Lake's native lint driver ([`VulnologyTests/Lint.lean`](VulnologyTests/Lint.lean))—scans all Lean files for `sorry`/`axiom`/`unsafe`, audits kernel axiom footprints across `Vulnology.Core` & `Vulnology.Adapters`, and verifies MITRE CWE View-1000/1003 inventory completeness and README links.

Full library builds (default `lake build` only compiles the verifier and its adapters):

```sh
lake build Vulnology                      # Full 2,550+ module CWE 5.0 formalization library
lake build VulnologyExamples              # Standalone concrete example fixtures
lake build VulnologyTests                 # All 10,115 native Lean proof, rejection & corpus tests
```

## Repository layout

- [`lakefile.toml`](lakefile.toml) — Native Lake package configuration (`Vulnology`, `VulnologyExamples`, `VulnologyTests`, `vulnology`, `testDriver`, `lintDriver`).
- [`Vulnology/Core/`](Vulnology/Core/) — Core verification primitives (`DecidableWeakness`, `of_witness_true`, kernel axiom audit, native SHA-256).
- [`Vulnology/Adapters/`](Vulnology/Adapters/) & [`Vulnology/Runner/`](Vulnology/Runner/) — Direct typed-evidence CWE adapters (12 families, 32 direct / 39 total with parent lifts) and the native Lean 4 in-process kernel verifier (`lake exe vulnology`).
- [`Vulnology/Theories/`](Vulnology/Theories/) — Reusable Lean theories (transition systems, observations, material decoding, provenance, specifications).
- [`Vulnology/CWE/`](Vulnology/CWE/) & [`Vulnology/Mod/`](Vulnology/Mod/) — Pure native Lake CWE 5.0 formalization modules.
- [`VulnologyExamples/`](VulnologyExamples/) — Standalone Lake library of concrete CWE example instances, cleanly separated from core definitions.
- [`VulnologyTests/`](VulnologyTests/) — Pure native Lake test & lint library (`Main.lean`, `Lint.lean`, `Assert.lean`, `Corpus/`, `Proofs/`, `Rejections/`, `Smoke.lean`).
- [`vulnlib/cwe/`](vulnlib/cwe/) — Static MITRE CWE 5.0 [Catalog snapshot](vulnlib/cwe/catalog.json) and View-1000/1003 coverage [Inventory](vulnlib/cwe/inventory.json).

## Contributing

Place domain-independent models in `Vulnology/Theories/`, CWE definitions or classification theorems in `Vulnology/CWE/`, direct-evidence adapters in `Vulnology/Adapters/`, concrete examples in `VulnologyExamples/`, and positive/negative tests in `VulnologyTests/`. Pair every premise-sensitive theorem with a boundary counterexample and verify with `lake test && lake lint`.

## License and provenance

Developed by [ChainReactors](https://www.chainreactors.ai) and licensed under the [PolyForm Noncommercial License 1.0.0](LICENSE) (noncommercial use only; for commercial licensing, contact [ChainReactors](https://www.chainreactors.ai)). See [NOTICE](NOTICE) for required copyright notices. The catalog snapshot pins upstream MITRE CWE 5.0 ([CWE catalog](vulnlib/cwe/catalog.json)).
