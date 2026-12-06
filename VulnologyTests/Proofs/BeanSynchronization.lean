import Vulnology.CWE.BeanSynchronization

namespace VulnologyTests.Proofs.BeanSynchronization

theorem case_574_distinct_jvms : (
open CWE CWE.BeanSynchronization in ∀ {JVM Key : Type} {first second : JVM} (sameKey : Key), first ≠ second → (first,sameKey) ≠ (second,sameKey)
) :=
@CWE.BeanSynchronization.separate_jvms

end VulnologyTests.Proofs.BeanSynchronization
