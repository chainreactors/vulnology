import Vulnology.CWE.Encapsulation

namespace VulnologyTests.Proofs.Encapsulation

theorem encapsulation_member_exposure : (
open CWE CWE.Encapsulation in ∀ s : MemberSurface, s.violated = true ↔ InsufficientEncapsulation s.boundary
) :=
open CWE.Encapsulation in MemberSurface.violated_iff

theorem encapsulation_critical_declaration : (
open CWE CWE.Encapsulation in ∀ d : DataDeclaration, d.violated = true ↔ CriticalDataElementDeclaredPublic d.model d.site
) :=
open CWE.Encapsulation in DataDeclaration.violated_iff

theorem encapsulation_protected_detail : (
open CWE CWE.Encapsulation in (MemberSurface.mk 1 .protectedAccess .privateAccess .representation).violated = true
) :=
rfl

theorem encapsulation_opaque_interface : (
open CWE CWE.Encapsulation in (MemberSurface.mk 1 .publicAccess .privateAccess .interfaceOnly).violated = false
) :=
rfl

theorem encapsulation_declared_private : (
open CWE CWE.Encapsulation in (DataDeclaration.mk 5 .privateAccess true .privateAccess).violated = false
) :=
rfl

theorem encapsulation_declared_protected : (
open CWE CWE.Encapsulation in (DataDeclaration.mk 5 .protectedAccess true .privateAccess).violated = false
) :=
rfl

theorem encapsulation_critical_public : (
open CWE CWE.Encapsulation in (DataDeclaration.mk 5 .publicAccess true .privateAccess).violated = true
) :=
rfl

theorem encapsulation_public_allowed : (
open CWE CWE.Encapsulation in (DataDeclaration.mk 5 .publicAccess true .publicAccess).violated = false
) :=
rfl

theorem encapsulation_criticality_independent : (
open CWE CWE.Encapsulation in (DataDeclaration.mk 5 .publicAccess false .privateAccess).violated = false ∧ (MemberSurface.mk 5 .publicAccess .privateAccess .implementation).violated = true
) :=
And.intro rfl rfl

theorem encapsulation_matching_detail : (
open CWE CWE.Encapsulation in ∀ (d : DataDeclaration) (k : Disclosure), CriticalDataElementDeclaredPublic d.model d.site → k ≠ .interfaceOnly → InsufficientEncapsulation (MemberSurface.mk d.site d.actual .privateAccess k).boundary
) :=
open CWE.Encapsulation in by intro d k bad detail; exact DataDeclaration.revealed_private_detail bad detail

end VulnologyTests.Proofs.Encapsulation
