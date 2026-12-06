import Vulnology.CWE.SpecialElementModel
import Vulnology.CWE.CWE116OutputEncoding
import Vulnology.CWE.CWE94CodeInjection

/-! CWE-95, Variant. Unneutralized directives reach a dynamic evaluation
call. Code generation alone does not establish this use context. -/
namespace CWE

abbrev DynamicCodeInjection (c : CodeFlow Input Wire Meaning) (input : Input) : Prop :=
  CodeInjection c input ∧ c.use input = .dynamicEvaluation

theorem dynamicCodeInjection_implies_codeInjection
    {c : CodeFlow Input Wire Meaning} {input : Input}
    (h : DynamicCodeInjection c input) : CodeInjection c input := h.1

end CWE
