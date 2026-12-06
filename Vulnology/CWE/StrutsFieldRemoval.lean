import Vulnology.CWE.StrutsValidatorProperty
import Vulnology.CWE.CWE1164IrrelevantCode

namespace CWE.Struts

theorem orphan_to_irrelevant {S K F I T O : Type} {b : Binding S K F} {v : Form S K F} {field : F} {m : CodeRemoval I T O} {site}
    (orphan : StrutsValidatorWithoutFormField b v field) (present : m.occurs site)
    (effects : ∀ i o, ¬ (m.original i o ↔ m.without site i o) → field ∈ b.properties) : IrrelevantCode m site :=
  m.irrelevant_of_absent_dependency present effects orphan.2.2

end CWE.Struts
