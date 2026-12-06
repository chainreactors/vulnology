namespace CWE

/-- One actual implementation and advertised algorithm edition. Steps denote
applicable obligations in that edition. Adding a repair to the same implementation
preserves its inputs, key law, and all behavior outside those restored steps. -/
structure CryptographicSteps (Step Guarantee : Type) where
  required : List Step
  implemented : List Step
  advertised : List Guarantee
  provides : List Step → Guarantee → Prop

namespace CryptographicSteps

def repairs {S : Type} : List S → List (List S)
  | [] => [[]]
  | x :: xs => let tail := repairs xs; tail ++ tail.map (x :: ·)

theorem mem_repairs {S : Type} {restored omitted : List S} :
    restored ∈ repairs omitted ↔ restored.Sublist omitted := by
  induction omitted generalizing restored with
  | nil => simp [repairs]
  | cons step steps ih =>
    simp only [repairs, List.mem_append, List.mem_map, List.sublist_cons_iff, ih]
    exact or_congr Iff.rfl ⟨fun ⟨r, h, eq⟩ => ⟨r, eq.symm, h⟩,
      fun ⟨r, eq, h⟩ => ⟨r, h, eq.symm⟩⟩

def omitted {S G : Type} [DecidableEq S] (m : CryptographicSteps S G) :=
  m.required.filter (fun step => decide (step ∉ m.implemented))

def loss {S G : Type} (m : CryptographicSteps S G) (restored : List S) : Prop :=
  ∃ guarantee ∈ m.advertised, ¬ m.provides [] guarantee ∧ m.provides restored guarantee

end CryptographicSteps

def MissingCryptographicStep {S G : Type} [DecidableEq S] (m : CryptographicSteps S G) : Prop :=
  (∃ step ∈ m.required, step ∉ m.implemented) ∧
  ∃ restored ∈ CryptographicSteps.repairs m.omitted, m.loss restored

namespace CryptographicSteps

theorem complete {S G : Type} [DecidableEq S] {m : CryptographicSteps S G}
    (allSteps : ∀ s ∈ m.required, s ∈ m.implemented) : ¬ MissingCryptographicStep m :=
  fun ⟨⟨s,required,missing⟩,_⟩ => missing (allSteps s required)

theorem preserves_promises {S G : Type} [DecidableEq S] {m : CryptographicSteps S G}
    (retained : ∀ g ∈ m.advertised, m.provides [] g) : ¬ MissingCryptographicStep m :=
  fun ⟨_,_,_,g,advertised,lost,_⟩ => lost (retained g advertised)

theorem unrelated_loss {S G : Type} [DecidableEq S] {m : CryptographicSteps S G}
    (unchanged : ∀ restored ∈ repairs m.omitted, ∀ g ∈ m.advertised, m.provides restored g → m.provides [] g) :
    ¬ MissingCryptographicStep m :=
  fun ⟨_,restored,allowed,g,advertised,lost,recovered⟩ => lost (unchanged restored allowed g advertised recovered)

end CryptographicSteps
end CWE
