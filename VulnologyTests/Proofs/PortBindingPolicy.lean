import Vulnology.CWE.PortBindingPolicy

namespace VulnologyTests.Proofs.PortBindingPolicy

theorem case_605_same_socket : (
open CWE in ∀ {Q S N T : Type} {p : PortBindingPolicy Q S N T} {a b}, (p.lease a).socket = (p.lease b).socket → ¬ MultipleBindsToSamePort p a b
) :=
@CWE.PortBindingPolicy.same_socket

theorem case_605_separate_lifetimes : (
open CWE in ∀ {Q S N T : Type} {p : PortBindingPolicy Q S N T} {a b}, (∀ t, (p.lease a).active t → ¬ (p.lease b).active t) → ¬ MultipleBindsToSamePort p a b
) :=
@CWE.PortBindingPolicy.separate_lifetimes

theorem case_605_shared_instant : (
open CWE in ∀ {S N T : Type} (a b : PortLease S N T), a.overlaps b ↔ ∃ t, a.active t ∧ b.active t
) :=
@CWE.PortLease.overlaps_iff

end VulnologyTests.Proofs.PortBindingPolicy
