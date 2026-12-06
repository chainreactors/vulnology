import Vulnology.CWE.RandomSchemeBoundaries

namespace VulnologyTests.Proofs.RandomSchemeBoundaries

theorem case_331_same_law_security_use : (
open CWE CWE.FiniteRandomness CWE.FiniteRandomness.Examples in ∀ {S L R T : Type} {m : RandomScheme S L} {s : S} {r : EntropyRule L R T} {use : RandomUse S L}, InsufficientEntropy m s r → use.relies s → (∀ law, m.applied s law → r.shortfall law → use.consumes s law ∧ ¬ use.adequate s law) → UseOfInsufficientlyRandomValues m s use
) :=
fun {_ _ _ _} {_ _ _ _} bad relies uses => CWE.RandomScheme.securityUse_of_failure bad relies uses

theorem case_334_same_law_security_use : (
open CWE CWE.FiniteRandomness CWE.FiniteRandomness.Examples in ∀ {S L V : Type} {m : RandomScheme S L} {s : S} {r : SpaceRule L V} {use : RandomUse S L}, SmallSpaceOfRandomValues m s r → use.relies s → (∀ law, m.applied s law → r.shortfall law → use.consumes s law ∧ ¬ use.adequate s law) → UseOfInsufficientlyRandomValues m s use
) :=
fun {_ _ _} {_ _ _ _} bad relies uses => CWE.RandomScheme.securityUse_of_failure bad relies uses

theorem case_331_distinct_measures : (
open CWE CWE.FiniteRandomness CWE.FiniteRandomness.Examples in InsufficientEntropy (.observed weighted) () (entropyRule .minEntropy 2) ∧ ¬ InsufficientEntropy (.observed weighted) () (entropyRule .collisionEntropy 2)
) :=
CWE.FiniteRandomness.Examples.measures_disagree

theorem case_334_same_capacity : (
open CWE CWE.FiniteRandomness CWE.FiniteRandomness.Examples in ¬ SmallSpaceOfRandomValues (.observed weighted) () (spaceRule 6) ∧ ¬ SmallSpaceOfRandomValues (.observed uniform) () (spaceRule 6) ∧ ¬ InsufficientEntropy (.observed uniform) () (entropyRule .minEntropy 2)
) :=
CWE.FiniteRandomness.Examples.same_capacity

theorem case_331_routine_use : (
open CWE CWE.FiniteRandomness CWE.FiniteRandomness.Examples in InsufficientEntropy (.observed weighted) () (entropyRule .minEntropy 2) ∧ ¬ UseOfInsufficientlyRandomValues (.observed weighted) () (usage false true (fun _ => False))
) :=
CWE.FiniteRandomness.Examples.routine_shortfall

theorem case_334_unconsumed_space : (
open CWE CWE.FiniteRandomness CWE.FiniteRandomness.Examples in SmallSpaceOfRandomValues (.observed uniform) () (spaceRule 7) ∧ ¬ UseOfInsufficientlyRandomValues (.observed uniform) () (usage true false (fun _ => False))
) :=
CWE.FiniteRandomness.Examples.unconsumed_space

theorem case_331_missing_reading : (
open CWE CWE.FiniteRandomness CWE.FiniteRandomness.Examples in ∀ {S L R T : Type} (m : RandomScheme S L) (s : S) (r : EntropyRule L R T), (∀ d, m.applied s d → r.measure d = none) → ¬ InsufficientEntropy m s r
) :=
@CWE.FiniteRandomness.Examples.missing_reading

theorem case_334_exact_support : (
open CWE CWE.FiniteRandomness CWE.FiniteRandomness.Examples in ∀ {V : Type} [DecidableEq V] (d : Law V), d.space.values.Nodup ∧ ∀ v, v ∈ d.space.values ↔ 0 < mass v d.tickets
) :=
fun {_} [_] d => ⟨d.space.distinct, d.space.complete⟩

end VulnologyTests.Proofs.RandomSchemeBoundaries
