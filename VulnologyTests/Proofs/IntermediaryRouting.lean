import Vulnology.CWE.IntermediaryRouting

namespace VulnologyTests.Proofs.IntermediaryRouting

theorem case_441_to_610 : (
open CWE in ∀ {O S M R N : Type} {m : Intermediary O S M R} {ref : ControlledReference O N R} {o : O}
    (name : S → M → N), UnintendedProxyOrIntermediary m o → ref.reference.inScope o →
    (∀ s msg, m.received o s msg → ref.reference.supplied o (name s msg) ∧ ref.externallyControlled o (name s msg)) →
    (∀ s msg r, m.received o s msg → m.forwarded o msg r →
      ref.reference.resolves o (name s msg) r ∧ ref.reference.uses o (name s msg) r) →
    (∀ r, m.outside o r → ¬ ref.reference.intended o r) → ExternallyControlledReferenceToAnotherSphere ref o
) :=
@CWE.Intermediary.controlled_route

theorem case_441_fixed_recipient : (
open CWE in ∃ (m : Intermediary Unit Unit Unit Unit) (ref : ControlledReference Unit Unit Unit),
    UnintendedProxyOrIntermediary m () ∧ ¬ ExternallyControlledReferenceToAnotherSphere ref ()
) :=
CWE.Intermediary.fixed_recipient

end VulnologyTests.Proofs.IntermediaryRouting
