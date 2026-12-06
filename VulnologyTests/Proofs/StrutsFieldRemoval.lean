import Vulnology.CWE.StrutsFieldRemoval

namespace VulnologyTests.Proofs.StrutsFieldRemoval

theorem case_110_to_1164 : (
open CWE CWE.Struts in ∀ {S K F : Type} {b : Binding S K F} {v : Form S K F} {field : F} {I T O : Type} {m : CodeRemoval I T O} {site} (bad : StrutsValidatorWithoutFormField b v field) (present : m.occurs site) (effects : ∀ i o, ¬ (m.original i o ↔ m.without site i o) → field ∈ b.properties), IrrelevantCode m site
) :=
fun bad present effects => CWE.Struts.orphan_to_irrelevant bad present effects

end VulnologyTests.Proofs.StrutsFieldRemoval
