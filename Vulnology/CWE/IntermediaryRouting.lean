import Vulnology.CWE.IntermediaryOrigin
import Vulnology.CWE.ExternalReference

namespace CWE.Intermediary

/-- Routing may select a destination independently of the inbound message.
The bridge requires evidence that the upstream supplied and controlled a name
and that the same forwarding operation actually resolved and used it. -/
theorem controlled_route {O S M R N : Type} {m : Intermediary O S M R} {ref : ControlledReference O N R} {o : O}
    (name : S → M → N) (bad : UnintendedProxyOrIntermediary m o) (scope : ref.reference.inScope o)
    (input : ∀ s msg, m.received o s msg →
      ref.reference.supplied o (name s msg) ∧ ref.externallyControlled o (name s msg))
    (route : ∀ s msg r, m.received o s msg → m.forwarded o msg r →
      ref.reference.resolves o (name s msg) r ∧ ref.reference.uses o (name s msg) r)
    (unintended : ∀ r, m.outside o r → ¬ ref.reference.intended o r) :
    ExternallyControlledReferenceToAnotherSphere ref o := by
  obtain ⟨s, msg, r, received, sent, outside, _⟩ := bad
  exact ⟨name s msg, r, scope, (input s msg received).1, (input s msg received).2,
    (route s msg r received sent).1, (route s msg r received sent).2, unintended r outside⟩

/-- A fixed external recipient can lose origin information even though the
upstream cannot select any reference. The occurrence still forwards a message. -/
theorem fixed_recipient :
    ∃ (m : Intermediary Unit Unit Unit Unit) (ref : ControlledReference Unit Unit Unit),
      UnintendedProxyOrIntermediary m () ∧ ¬ ExternallyControlledReferenceToAnotherSphere ref () := by
  refine ⟨⟨fun _ _ _ => True, fun _ _ _ => True, fun _ _ => True, fun _ _ _ _ => False⟩,
    ⟨⟨fun _ => True, fun _ _ => False, fun _ _ _ => True, fun _ _ => True,
       fun _ _ _ => True⟩, fun _ _ => False⟩, ⟨(), (), (), trivial, trivial, trivial, id⟩, ?_⟩
  rintro ⟨_, _, _, _, control, _⟩
  exact control

end CWE.Intermediary
