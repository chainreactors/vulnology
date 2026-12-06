import VulnologyExamples.ContainerStorageExamples

namespace VulnologyTests.Proofs.ContainerStorageExamples

theorem case_579_retained_filtered : (
open CWE CWE.ContainerStorage CWE.ContainerStorage.Examples in plain.session ∧ plain.withoutMarker ∧ ¬ plain.disk
) :=
CWE.ContainerStorage.Examples.filtered

theorem case_579_nominal_graph : (
open CWE CWE.ContainerStorage CWE.ContainerStorage.Examples in (card false).session ∧ (card false).disk ∧ ¬ (card false).withoutMarker
) :=
CWE.ContainerStorage.Examples.wrapped

theorem case_579_writable : (
open CWE CWE.ContainerStorage CWE.ContainerStorage.Examples in ¬ (card true).session ∧ ¬ (card true).disk
) :=
CWE.ContainerStorage.Examples.writable

theorem case_579_without_573 : (
open CWE CWE.ContainerStorage CWE.ContainerStorage.Examples in plain.session ∧ ¬ ImproperFollowingOfSpecificationByCaller (sessionContract plain.model () portable (fun _ _ _ _ => False)) ()
) :=
CWE.ContainerStorage.Examples.without_requirement

theorem case_594_selected : (
open CWE CWE.ContainerStorage CWE.ContainerStorage.Examples in (card false).session ∧ (card false).disk ∧ ¬ (card false).withoutMarker
) :=
CWE.ContainerStorage.Examples.wrapped

theorem case_594_memory : (
open CWE CWE.ContainerStorage CWE.ContainerStorage.Examples in inMemory.session ∧ ¬ inMemory.disk
) :=
CWE.ContainerStorage.Examples.memory

theorem case_594_application : (
open CWE CWE.ContainerStorage CWE.ContainerStorage.Examples in ¬ appOnly.session ∧ appOnly.disk ∧ (flush .application).scope () () () = .application
) :=
CWE.ContainerStorage.Examples.application

theorem case_594_routine : (
open CWE CWE.ContainerStorage CWE.ContainerStorage.Examples in (card false).disk ∧ ¬ (flush .session).disrupted (card false).model () () ()
) :=
CWE.ContainerStorage.Examples.routine

theorem case_594_without_1076 : (
open CWE CWE.ContainerStorage CWE.ContainerStorage.Examples in (card false).disk ∧ ¬ InsufficientAdherenceToConventions (⟨card false,.sourceCode,[]⟩ : Conventions.Assessment Observation Unit Empty)
) :=
CWE.ContainerStorage.Examples.without_convention

end VulnologyTests.Proofs.ContainerStorageExamples
