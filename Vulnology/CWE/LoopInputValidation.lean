import Vulnology.CWE.CWE1284QuantityValidation

namespace CWE

/-- The occurrence identifies the received input, including its provenance
and version. Each loop supplies the validation required before its condition
uses that input. A condition may depend on it indirectly through other values. -/
structure LoopInput (Input Loop : Type) where
  controls : Input → Loop → Prop
  validation : Loop → InputValidation Input

def UncheckedInputForLoopCondition (m : LoopInput I L) (i : I) (l : L) : Prop :=
  m.controls i l ∧ ImproperInputValidation (m.validation l) i

namespace LoopInput

theorem missing_or_wrong (m : LoopInput I L) (i : I) (l : L) :
    UncheckedInputForLoopCondition m i l ↔ m.controls i l ∧ (m.validation l).Applies i ∧
      ((m.validation l).site.check i = none ∨ ∃ b, (m.validation l).site.check i = some b ∧
        ¬ Decision.Agrees ((m.validation l).property i) b) :=
  and_congr_right fun _ => inputValidation_iff_missing_or_wrong

/-- This transfer requires an input which specifies a quantity, with the
same required validation occurrence and a matching property on that input. -/
theorem quantity_failure (m : LoopInput I L) (i : I) (l : L) (q : ProjectedValidation I Q)
    (sameSite : q.site = (m.validation l).site) (sameProperty : q.valid (q.extract i) ↔ (m.validation l).property i)
    (bad : UncheckedInputForLoopCondition m i l) : ImproperQuantityValidation q i := by
  obtain ⟨_, applies, wrong⟩ := bad
  refine ⟨?_, ?_⟩
  · simpa [InputValidation.Applies, ProjectedValidation.validation, sameSite] using applies
  · rintro ⟨decision, checked, correct⟩
    exact wrong ⟨decision, by simpa [ProjectedValidation.validation, sameSite] using checked, correct.trans sameProperty⟩

/-- For a continue/stop flag, a correct quantity check on the same request
does not discharge the missing validation of the flag. -/
theorem flag_without_quantity_failure :
    ∃ (m : LoopInput Bool Unit) (q : ProjectedValidation Bool Nat),
      UncheckedInputForLoopCondition m true () ∧ ¬ ImproperQuantityValidation q true := by
  let site : ValidationSite Bool := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => none⟩
  let m : LoopInput Bool Unit := ⟨fun _ _ => True, fun _ => ⟨site, fun _ => True⟩⟩
  let q : ProjectedValidation Bool Nat := ⟨{site with check := fun _ => some true}, fun _ => 1, (· ≤ 2)⟩
  exact ⟨m, q, ⟨trivial, ⟨trivial, trivial, trivial⟩, Decision.absent_not_correct _⟩,
    correctValidation_excludes_improperInputValidation ⟨true, rfl, by decide⟩⟩

end LoopInput
end CWE
