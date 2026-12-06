import Vulnology.CWE.CWE911ReferenceCountUpdate

namespace VulnologyTests.Proofs.CWE911ReferenceCountUpdate

theorem case_911_to_664_refinement : (
open CWE in ∀ {State Event Resource : Type}
  {m : ReferenceCounting State Event Resource},
  (∀ (before : State) (event : Event) (after : State) (resource : Resource),
      m.protocol.step before event after →
        m.IncorrectAt before event after resource → ¬m.protocol.controlled after resource) →
    ImproperReferenceCountUpdate m → ImproperResourceControl m.protocol m.initial
) :=
@CWE.referenceCountUpdate_implies_resourceControl

end VulnologyTests.Proofs.CWE911ReferenceCountUpdate
