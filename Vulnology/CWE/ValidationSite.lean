import Vulnology.CWE.Decision

/-! Required validation occurrences and their independently approved property.
Shared by input validation and certificate checks; absence is distinct from a
performed rejection. The occurrence fixes the actual material and context. -/
namespace CWE

structure ValidationSite (Input : Type u) where
  inScope : Input → Prop
  received : Input → Prop
  mustValidate : Input → Prop
  check : Input → Option Bool

structure InputValidation (Input : Type u) where
  site : ValidationSite Input
  property : Input → Prop

abbrev InputValidation.Applies (v : InputValidation Input) (input : Input) : Prop :=
  v.site.inScope input ∧ v.site.received input ∧ v.site.mustValidate input

abbrev InputValidation.Correct (v : InputValidation Input) (input : Input) : Prop :=
  Decision.Correct (v.property input) (v.site.check input)

end CWE
