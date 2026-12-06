import VulnologyExamples.BeanSynchronizationExamples

namespace VulnologyTests.Proofs.BeanSynchronizationExamples

theorem case_574_cross_instance : (
open CWE CWE.BeanSynchronization CWE.BeanSynchronization.Examples in EJBUseOfSynchronizationPrimitives shared (shared.spec false)
) :=
CWE.BeanSynchronization.Examples.restricted

theorem case_574_singleton_versions : (
open CWE CWE.BeanSynchronization CWE.BeanSynchronization.Examples in ¬ EJBUseOfSynchronizationPrimitives (singleton .core40) ((singleton .core40).spec false) ∧ EJBUseOfSynchronizationPrimitives (singleton .catalogueQuotation) ((singleton .catalogueQuotation).spec false)
) :=
CWE.BeanSynchronization.Examples.versioned_singleton

theorem case_574_container_singleton : (
open CWE CWE.BeanSynchronization CWE.BeanSynchronization.Examples in EJBUseOfSynchronizationPrimitives container (container.spec false)
) :=
CWE.BeanSynchronization.Examples.container_managed

theorem case_574_same_instance : (
open CWE CWE.BeanSynchronization CWE.BeanSynchronization.Examples in ¬ EJBUseOfSynchronizationPrimitives localOnly (localOnly.spec false)
) :=
CWE.BeanSynchronization.Examples.same_instance

theorem case_574_ordinary_component : (
open CWE CWE.BeanSynchronization CWE.BeanSynchronization.Examples in ¬ EJBUseOfSynchronizationPrimitives regular (regular.spec false)
) :=
CWE.BeanSynchronization.Examples.outside_component

theorem case_574_without_695 : (
open CWE CWE.BeanSynchronization CWE.BeanSynchronization.Examples in EJBUseOfSynchronizationPrimitives shared (shared.spec false) ∧ ¬ UseOfLowLevelFunctionality (shared.spec false) shared.coordinationAt
) :=
CWE.BeanSynchronization.Examples.before_entry

theorem case_574_without_821 : (
open CWE CWE.BeanSynchronization CWE.BeanSynchronization.Examples in EJBUseOfSynchronizationPrimitives shared (shared.spec false) ∧ ¬ IncorrectSynchronization (shared.protocol () (fun _ _ _ _ => True) coordinated) ()
) :=
CWE.BeanSynchronization.Examples.correct_deployment

end VulnologyTests.Proofs.BeanSynchronizationExamples
