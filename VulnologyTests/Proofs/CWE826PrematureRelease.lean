import Vulnology.CWE.CWE826PrematureRelease

namespace VulnologyTests.Proofs.CWE826PrematureRelease

theorem case_826_to_666_refinement : (
open CWE in ∀ {Resource : Type} {Moment : Type} {Actor : Type}
  (h : ResourceHistory Resource Moment) (intendsUse : Resource → Moment → Actor → Prop) (r : Resource) (t : Moment),
  PrematureResourceRelease h intendsUse r t ↔ OperationInWrongPhase (h.releasePhase intendsUse) r t
) :=
@CWE.prematureRelease_iff_wrongReleasePhase

end VulnologyTests.Proofs.CWE826PrematureRelease
