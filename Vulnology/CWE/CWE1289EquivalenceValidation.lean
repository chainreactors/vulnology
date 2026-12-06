import Vulnology.CWE.InputValidationProperties

/-! CWE-1289, Base. Validate whether a reference is equivalent to a potentially
unsafe value using actual resolution, not only spelling equality. -/
namespace CWE

abbrev ImproperEquivalenceValidation
    (p : EquivalenceValidation Input Resource) (input : Input) : Prop :=
  ImproperInputValidation p.validation input

theorem equivalence_check_accepts_no_unsafe_alias
    {p : EquivalenceValidation Input Resource} {input : Input} {resource : Resource}
    (correct : p.validation.Correct input) (accepted : p.site.check input = some true)
    (resolves : p.resolves input resource) : ¬ p.forbidden resource :=
  Decision.accepted_implies_property correct accepted resource resolves

end CWE
