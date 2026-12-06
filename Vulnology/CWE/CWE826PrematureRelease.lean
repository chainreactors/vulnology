import Vulnology.CWE.CWE666ResourcePhase
import Vulnology.CWE.ResourceLifetime

namespace CWE

variable {Resource : Type u} {Moment : Type v} {Actor : Type w}

/-- CWE-826. A completed release and an independent outstanding intended use
coincide for the same lifetime. The actor can be the product or another party.
Intent is evaluated at release and does not require a subsequent use event. -/
def PrematureResourceRelease (h : ResourceHistory Resource Moment)
    (intendsUse : Resource → Moment → Actor → Prop) (r : Resource) (t : Moment) : Prop :=
  h.inScope r t ∧ h.released r t ∧ ∃ actor, intendsUse r t actor

def ResourceHistory.releasePhase (h : ResourceHistory Resource Moment)
    (intendsUse : Resource → Moment → Actor → Prop) : ResourcePhasePolicy Resource Moment Unit Prop :=
  .single h.inScope h.released (fun r t => ∃ actor, intendsUse r t actor)

theorem prematureRelease_iff_wrongReleasePhase (h : ResourceHistory Resource Moment)
    (intendsUse : Resource → Moment → Actor → Prop) (r : Resource) (t : Moment) :
    PrematureResourceRelease h intendsUse r t ↔ OperationInWrongPhase (h.releasePhase intendsUse) r t :=
  (ResourcePhasePolicy.single_wrongPhase_iff h.inScope h.released (fun r t => ∃ actor, intendsUse r t actor) r t).symm

end CWE
