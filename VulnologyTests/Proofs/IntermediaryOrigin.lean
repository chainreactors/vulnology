import Vulnology.CWE.IntermediaryOrigin

namespace VulnologyTests.Proofs.IntermediaryOrigin

theorem case_441_preserved_origin : (
open CWE in ∀ {O S M R : Type} (m : Intermediary O S M R) (o : O),
    (∀ s msg r, m.received o s msg → m.forwarded o msg r → m.outside o r → m.preserves o s msg r) →
    ¬ UnintendedProxyOrIntermediary m o
) :=
by rintro _ _ _ _ m o kept ⟨s,msg,r,received,sent,outside,lost⟩; exact lost (kept s msg r received sent outside)

end VulnologyTests.Proofs.IntermediaryOrigin
