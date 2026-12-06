import Vulnology.CWE.SpecialElementModel
import Vulnology.CWE.CWE116OutputEncoding
import Vulnology.CWE.CWE943QueryInjection

/-! CWE-89, Base. Input intended as data changes SQL command logic. Actual
SQL interpretation is a host-bound grammar, never inferred from a label alone. -/
namespace CWE

abbrev SQLInjection (q : QueryFlow Input Wire Meaning) (input : Input) : Prop :=
  QueryInjection q input ∧ q.language input = .sql

theorem sqlInjection_implies_queryInjection
    {q : QueryFlow Input Wire Meaning} {input : Input}
    (h : SQLInjection q input) : QueryInjection q input := h.1

end CWE
