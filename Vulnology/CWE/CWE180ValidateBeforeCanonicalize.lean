import Vulnology.CWE.ValidationOrderCore
import Vulnology.Mod.DataTransformation
import Vulnology.CWE.CWE1284QuantityValidation
import Vulnology.CWE.CWE1285IndexValidation
import Vulnology.CWE.CWE1286SyntaxValidation
import Vulnology.CWE.CWE1287TypeValidation
import Vulnology.CWE.CWE1288ConsistencyValidation
import Vulnology.CWE.CWE1289EquivalenceValidation

/-! CWE-180, Variant. A required decisive validation is performed before this
same canonicalization, contrary to the approved ordering requirement. Checking
raw format early or canonicalizing without a check does not establish it. -/
namespace CWE

abbrev ValidateBeforeCanonicalize (c : Canonicalization Request Value)
    (sequence : ValidationOrder c.transformation Moment) (request : Request) : Prop :=
  sequence.decisiveEarly request

theorem canonicalization_with_protection_implies_earlyValidation
    {c : Canonicalization Request Value} {s : ValidationOrder c.transformation Moment} {r p}
    (early : ValidateBeforeCanonicalize c s r) (bound : p r (c.transformation.input r) (c.transformation.output r))
    (modifies : ∃ x y, p r x y ∧ x ≠ y) : EarlyValidation s p r :=
  ⟨early, bound, modifies⟩

theorem canonicalizeFirst_excludes_validateBeforeCanonicalize
    {c : Canonicalization Request Value} {sequence : ValidationOrder c.transformation Moment}
    {request : Request}
    (correct : sequence.order.before (sequence.transformedAt request) (sequence.checkedAt request)) :
    ¬ ValidateBeforeCanonicalize c sequence request :=
  fun h => correctlyOrdered_excludes_earlyCheck correct h.2.2.2.2.2

end CWE
