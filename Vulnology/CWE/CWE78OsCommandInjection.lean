import Vulnology.CWE.SpecialElementModel
import Vulnology.CWE.CWE116OutputEncoding
import Vulnology.CWE.CWE77CommandInjection

/-! CWE-78, Base. Special elements change the intended OS command. The input
may affect arguments or program selection; a fixed prefix is not required. -/
namespace CWE

abbrev OSCommandInjection (c : CommandFlow Input Wire Meaning) (input : Input) : Prop :=
  CommandInjection c input ∧ c.language input = .operatingSystem

theorem osCommandInjection_implies_commandInjection
    {c : CommandFlow Input Wire Meaning} {input : Input}
    (h : OSCommandInjection c input) : CommandInjection c input := h.1

end CWE
