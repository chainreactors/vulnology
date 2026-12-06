import Vulnology.CWE.RenderedLayer

namespace VulnologyTests.Proofs.RenderedLayer

theorem case_1021_same_owner : (
open CWE in ∀ {O A D : Type} (m : LayerRestriction O A D) (o : O), m.owner o = m.product o → ¬ ImproperRestrictionOfRenderedUILayersOrFrames m o
) :=
fun _ _ same bad => bad.2.1 same

end VulnologyTests.Proofs.RenderedLayer
