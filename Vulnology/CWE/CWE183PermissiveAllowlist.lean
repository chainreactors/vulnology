import Vulnology.CWE.ValidationExamples
import Vulnology.CWE.InputListProtection

/-! CWE-183, Base. A policy list that the protection relies upon explicitly
allows the same input or input property even though that input is unsafe. -/
namespace CWE

abbrev PermissiveAllowlist (p : InputListProtection Input Key) (input : Input) : Prop :=
  p.Applies input ∧ p.mode = .allow ∧ p.Listed input ∧ ¬ p.validation.property input

theorem safeAllowlistedInputs_exclude_permissiveAllowlist {p : InputListProtection Input Key}
    (safe : ∀ input, p.Applies input → p.Listed input → p.validation.property input)
    (input : Input) : ¬ PermissiveAllowlist p input := by
  rintro ⟨applies, _, listed, notSafe⟩
  exact notSafe (safe input applies listed)

theorem permissiveAllowlist_with_acceptance_implies_improperInputValidation
    {p : InputListProtection Input Key} {input : Input} (h : PermissiveAllowlist p input)
    (accepted : p.validation.site.check input = some true) :
    ImproperInputValidation p.validation input :=
  InputListProtection.acceptedUnsafe_implies_improperInputValidation h.1 accepted h.2.2.2

end CWE
