import Vulnology.CWE.XmlReferenceConsequences

namespace VulnologyTests.Proofs.XmlReferenceConsequences

theorem case_827_separate_consequences : (
open CWE CWE.XmlReferences in ∀ {R U D O : Type} {m : Model R U D O} {r : R} (observed : R → D → Impact → Prop) (k : Impact), (∀ doc, ¬ observed r doc k) → ¬ subsequent m r observed k
) :=
@CWE.XmlReferences.no_subsequent

end VulnologyTests.Proofs.XmlReferenceConsequences
