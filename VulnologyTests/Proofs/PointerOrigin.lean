import Vulnology.CWE.PointerOrigin

namespace VulnologyTests.Proofs.PointerOrigin

theorem case_822_linked : (
open CWE CWE.PointerOrigin in ∀ (e : Observation Nat Nat Nat), e.linked = true ↔ UntrustedPointerDereference e.flow ()
) :=
CWE.PointerOrigin.Observation.linked_iff

theorem case_822_read : (
open CWE CWE.PointerOrigin in UntrustedPointerDereference ((⟨(1,2), true, some (2,3), some (3,.read)⟩ : Observation Nat Nat Nat)).flow ()
) :=
(CWE.PointerOrigin.Observation.linked_iff _).mp rfl

theorem case_822_write : (
open CWE CWE.PointerOrigin in UntrustedPointerDereference ((⟨(1,2), true, some (2,3), some (3,.write)⟩ : Observation Nat Nat Nat)).flow ()
) :=
(CWE.PointerOrigin.Observation.linked_iff _).mp rfl

theorem case_822_invoke : (
open CWE CWE.PointerOrigin in UntrustedPointerDereference ((⟨(1,2), true, some (2,3), some (3,.invoke)⟩ : Observation Nat Nat Nat)).flow ()
) :=
(CWE.PointerOrigin.Observation.linked_iff _).mp rfl

theorem case_822_different_value : (
open CWE CWE.PointerOrigin in ¬ UntrustedPointerDereference (⟨(1,0),true,some (2,3),some (3,.read)⟩ : Observation Nat Nat Nat).flow ()
) :=
fun h => Bool.noConfusion ((CWE.PointerOrigin.Observation.linked_iff _).mpr h)

theorem case_822_different_pointer : (
open CWE CWE.PointerOrigin in ¬ UntrustedPointerDereference (⟨(1,2),true,some (2,3),some (4,.read)⟩ : Observation Nat Nat Nat).flow ()
) :=
fun h => Bool.noConfusion ((CWE.PointerOrigin.Observation.linked_iff _).mpr h)

theorem case_822_no_dereference : (
open CWE CWE.PointerOrigin in ¬ UntrustedPointerDereference (⟨(1,2),true,some (2,3),none⟩ : Observation Nat Nat Nat).flow ()
) :=
fun h => Bool.noConfusion ((CWE.PointerOrigin.Observation.linked_iff _).mpr h)

theorem case_822_trusted_provider : (
open CWE CWE.PointerOrigin in ¬ UntrustedPointerDereference (⟨(1,2),false,some (2,3),some (3,.read)⟩ : Observation Nat Nat Nat).flow ()
) :=
fun h => Bool.noConfusion ((CWE.PointerOrigin.Observation.linked_iff _).mpr h)

end VulnologyTests.Proofs.PointerOrigin
