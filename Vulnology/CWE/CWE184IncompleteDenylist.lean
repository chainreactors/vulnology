import Vulnology.CWE.CWE1284QuantityValidation
import Vulnology.CWE.CWE1285IndexValidation
import Vulnology.CWE.CWE1286SyntaxValidation
import Vulnology.CWE.CWE1287TypeValidation
import Vulnology.CWE.CWE1288ConsistencyValidation
import Vulnology.CWE.CWE1289EquivalenceValidation
import Vulnology.CWE.CWE183PermissiveAllowlist

/-! CWE-184, Base. The relied-upon list omits an input/property that requires
rejection or neutralization under the independently required safety policy. -/
namespace CWE

abbrev IncompleteDenylist (p : InputListProtection Input Key) (input : Input) : Prop :=
  p.Applies input ∧ p.mode = .deny ∧ ¬ p.Listed input ∧ ¬ p.validation.property input

theorem allUnsafeInputsListed_excludes_incompleteDenylist {p : InputListProtection Input Key}
    (complete : ∀ input, p.Applies input → ¬ p.validation.property input → p.Listed input)
    (input : Input) : ¬ IncompleteDenylist p input := by
  rintro ⟨applies, _, absent, notSafe⟩
  exact absent (complete input applies notSafe)

theorem incompleteDenylist_with_acceptance_implies_improperInputValidation
    {p : InputListProtection Input Key} {input : Input} (h : IncompleteDenylist p input)
    (accepted : p.validation.site.check input = some true) :
    ImproperInputValidation p.validation input :=
  InputListProtection.acceptedUnsafe_implies_improperInputValidation h.1 accepted h.2.2.2

end CWE
