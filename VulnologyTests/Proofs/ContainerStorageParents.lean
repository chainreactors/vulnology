import Vulnology.CWE.ContainerStorageParents

namespace VulnologyTests.Proofs.ContainerStorageParents

theorem case_579_to_573 : (
open CWE CWE.ContainerStorage in ∀ {E C S A O : Type} {m : Model E C S A O} {e c s a o} {std : CallerSpecification.Standard} {required : E → S → A → CallerSpecification.Standard → Prop}, NonSerializableObjectStoredInSession m e c s a o → required e s a std → ImproperFollowingOfSpecificationByCaller (sessionContract m c std required) e
) :=
by intro E C S A O m e c s a o std required bad applies; exact CWE.ContainerStorage.to_573 bad applies

theorem case_594_to_1076 : (
open CWE CWE.ContainerStorage in ∀ (a : Conventions.Assessment Observation Unit Empty), diskConvention ∈ a.approved → a.artifact.disk → InsufficientAdherenceToConventions a
) :=
CWE.ContainerStorage.to_1076

end VulnologyTests.Proofs.ContainerStorageParents
