import Vulnology.CWE.ValidationFramework
import Vulnology.CWE.InputValidationProperties

namespace CWE.ValidationFramework

/-- The parent requires a defect in checking the input property. Its decision
may have been supplied by another correct check of the same input. -/
theorem implies_input {m : Model I F U} {v : InputValidation I} {i : I}
    (applies : v.Applies i)
    (necessary : ∀ f provider actual, m.provided i provider f → m.applicable i f →
      m.observed i f actual → v.Correct i → ∃ call, actual = some call ∧ m.proper i f call)
    (wrong : ImproperUseOfValidationFramework m i) : ImproperInputValidation v i := by
  obtain ⟨_, f, provider, actual, ⟨provided, applicable⟩, seen, misused⟩ := wrong
  exact ⟨applies, fun correct => misused (necessary f provider actual provided applicable seen correct)⟩

theorem other_validator_checks_property :
    ∃ (m : Model Unit Unit Unit) (v : InputValidation Unit),
      ImproperUseOfValidationFramework m () ∧ v.Applies () ∧ ¬ ImproperInputValidation v () := by
  let v : InputValidation Unit := ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => some true⟩, fun _ => True⟩
  have correct : v.Correct () := ⟨true, rfl, by simp [Decision.Agrees, v]⟩
  exact ⟨one true none (fun _ => True), v, (one_iff _ _ _).mpr (by simp),
    ⟨trivial, trivial, trivial⟩, correctValidation_excludes_improperInputValidation correct⟩

end CWE.ValidationFramework
