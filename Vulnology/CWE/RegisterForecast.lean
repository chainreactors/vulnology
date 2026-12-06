import Vulnology.CWE.PredictableGenerator
import Vulnology.CWE.FiniteOutputHistory

namespace CWE.PrngRegister
open OutputHistory

abbrev Observations := Table Nat

def observation (t : Observations) (history : List Nat) : List Nat :=
  if t.visible history then history else []

/-- One forecast function sees only the reviewer's pre-draw observation. It
must succeed for every feasible state, including indistinguishable starts. -/
def exact : PredictionLimit Observations Unit where
  measured t _ := ∃ guess : List Nat → Option Nat, ∀ r ∈ t.rows, guess (observation t r.1) = some r.2
  exceeds _ := True

def consistent (t : Observations) : Prop :=
  ∀ a ∈ t.rows, ∀ b ∈ t.rows, observation t a.1 = observation t b.1 → a.2 = b.2

theorem exact_iff (t : Observations) : exact.shortfall t ↔ consistent t := by
  constructor
  · rintro ⟨_,⟨guess,predict⟩,_⟩ a ha b hb eq
    exact Option.some.inj ((predict a ha).symm.trans (eq ▸ predict b hb))
  · intro agrees
    refine ⟨(),⟨fun h => ((t.rows.find? (fun r => observation t r.1 == h)).map Prod.snd),?_⟩, trivial⟩
    intro row present
    cases found : t.rows.find? (fun r => observation t r.1 == observation t row.1) with
    | none => exact False.elim ((List.find?_eq_none.mp found row present) (by simp))
    | some matchRow =>
      have key : (observation t matchRow.1 == observation t row.1) = true := List.find?_some (p := fun r : List Nat × Nat => observation t r.1 == observation t row.1) found
      change Option.map Prod.snd _ = some row.2
      rw [found]
      exact congrArg some (agrees matchRow (List.mem_of_find?_eq_some found) row present
        (beq_iff_eq.mp key))

def output : AlgorithmOutput Unit Observations Nat where
  pseudorandom t := t.random = true
  emitted _ t v := ∃ row ∈ t.rows, row.2 = v

def use (t : Observations) (active : Bool) : RandomScheme Unit Observations :=
  ⟨fun _ applied => active = true ∧ applied = t⟩

def forecast (t : Observations) (active : Bool) :=
  UseOfPredictableAlgorithmInRandomNumberGenerator (use t active) () output exact

theorem forecast_iff (t : Observations) (active : Bool) :
    forecast t active ↔ active = true ∧ t.random = true ∧ t.rows ≠ [] ∧ consistent t := by
  constructor
  · rintro ⟨g,⟨used,eq⟩,rng,⟨_,row,mem,_⟩,predictable⟩
    subst g
    exact ⟨used,rng,fun empty => List.not_mem_nil (empty ▸ mem),(exact_iff t).mp predictable⟩
  · rintro ⟨used,rng,nonempty,coherent⟩
    obtain ⟨row,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨t,⟨used,rfl⟩,rng,⟨row.2,row,mem,rfl⟩,(exact_iff t).mpr coherent⟩

instance (t : Observations) (active : Bool) : Decidable (forecast t active) := by
  letI : Decidable (consistent t) := by unfold consistent; infer_instance
  exact decidable_of_iff _ (forecast_iff t active).symm

end CWE.PrngRegister
