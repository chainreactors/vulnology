import Vulnology.CWE.WebPageGeneration

namespace CWE.WebPageGeneration

/-- Evidence for a value used during page generation. A key denotes a stored
record version, and a page denotes a particular generation or DOM revision. -/
structure Sources (I W U K : Type) where
  controls : U → I → Prop
  request : I → W → Prop
  wrote : U → K → I → Prop
  read : K → I → W → Prop
  clientInput : I → W → Prop
  clientUpdate : I → W → W → Prop

variable {I W M U K : Type}

inductive Contribution (s : Sources I W U K) : U → I → W → Prop
  | request {a i w} : s.controls a i → s.request i w → Contribution s a i w
  | stored {a k i w} : s.wrote a k i → s.read k i w → Contribution s a i w
  | client {a i w} : s.controls a i → s.clientInput i w → Contribution s a i w
  | update {a i before after} : Contribution s a i before → s.clientUpdate i before after →
      Contribution s a i after

/-- An optional interpretation of the generic contribution relation. The
transitions certify that the same contribution reaches the indicated revision. -/
def withSources (g : WebPageGeneration I W M U) (s : Sources I W U K) : WebPageGeneration I W M U :=
  {g with contributes := Contribution s}

theorem stored_update (g : WebPageGeneration I W M U) (s : Sources I W U K)
    {a k i before after} (write : s.wrote a k i) (read : s.read k i before)
    (update : s.clientUpdate i before after) : (withSources g s).contributes a i after :=
  .update (.stored write read) update

theorem different_record : ∃ s : Sources Unit Unit Unit Bool, s.wrote () false () ∧
    s.read true () () ∧ ¬ Contribution s () () () := by
  let s : Sources Unit Unit Unit Bool :=
    ⟨fun _ _ => False, fun _ _ => False, fun _ k _ => k = false, fun k _ _ => k = true,
      fun _ _ => False, fun _ _ _ => False⟩
  refine ⟨s, rfl, rfl, ?_⟩
  intro h
  cases h with
  | request h _ | client h _ => exact h
  | stored write read => exact Bool.noConfusion (write.symm.trans read)
  | update _ h => exact h

end CWE.WebPageGeneration
