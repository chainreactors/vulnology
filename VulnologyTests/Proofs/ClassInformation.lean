import Vulnology.CWE.ClassInformation

namespace VulnologyTests.Proofs.ClassInformation

theorem case_498_public_items : (
open CWE in ∀ {E C I : Type} {m : ClassInformation E C I} {e c}, (∀ i, m.content.contains c i → ¬ m.content.sensitive i) → ¬ CloneableClassContainingSensitiveInformation m e c
) :=
by intro E C I m e c publicOnly; exact CWE.ClassInformation.public_contents publicOnly .cloning

theorem case_499_public_items : (
open CWE in ∀ {E C I : Type} {m : ClassInformation E C I} {e c}, (∀ i, m.content.contains c i → ¬ m.content.sensitive i) → ¬ SerializableClassContainingSensitiveData m e c
) :=
by intro E C I m e c publicOnly; exact CWE.ClassInformation.public_contents publicOnly .serialization

end VulnologyTests.Proofs.ClassInformation
