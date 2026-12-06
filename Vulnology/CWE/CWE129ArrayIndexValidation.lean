import Vulnology.CWE.CWE1284QuantityValidation
import Vulnology.CWE.CWE1285IndexValidation
import Vulnology.CWE.CWE1286SyntaxValidation
import Vulnology.CWE.CWE1287TypeValidation
import Vulnology.CWE.CWE1288ConsistencyValidation
import Vulnology.CWE.CWE1289EquivalenceValidation
import Vulnology.CWE.BufferAccessRules
import Vulnology.CWE.ArrayIndex

/-! CWE-129, Variant. Untrusted input influences the same index actually being
calculated/used for this array, and its required bounds validation is improper.
No out-of-bounds memory operation is inferred from this mechanism defect. -/
namespace CWE

universe u v
variable {Input : Type u} {ArrayId : Type v}

abbrev ImproperArrayIndexValidation (m : ArrayIndexValidation Input ArrayId) (input : Input) : Prop :=
  ImproperIndexValidation m.index input ∧
    m.untrustedInfluences input (m.index.position input) ∧
    m.calculatesOrUses input (m.index.target input) (m.index.position input)

theorem improperArrayIndexValidation_implies_improperIndexValidation
    {m : ArrayIndexValidation Input ArrayId} {input : Input}
    (h : ImproperArrayIndexValidation m input) : ImproperIndexValidation m.index input := h.1

theorem correctArrayChecks_exclude_improperArrayIndexValidation
    {m : ArrayIndexValidation Input ArrayId} {input : Input} (correct : m.index.validation.Correct input) :
    ¬ ImproperArrayIndexValidation m input :=
  fun h => correctValidation_excludes_improperInputValidation correct h.1

end CWE
