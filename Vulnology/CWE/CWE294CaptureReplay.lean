import Vulnology.CWE.AuthenticationExecutionModel
import Vulnology.Theories.EventOrder
import Vulnology.CWE.AuthenticationReplay

/-! CWE-294, Base, attack-oriented. Captured valid material establishes its
original identity again without approval to reuse it in the later occurrence.
The actor may legitimately own that identity yet fail a fresh-proof obligation.
Approved session/bearer reuse is distinct from unauthorized replay. -/
namespace CWE

structure CaptureReplay
    (m : AuthenticationReplay Site Identity Evidence Actor Message Target Moment)
    (original replay : Site) : Prop where
  originalAuthenticated : m.AuthenticatedOriginal original
  establishment : m.execution.EstablishedClaim replay
  unauthorizedReuse : ¬ m.replayAuthorized original replay
  captured : m.captured original (m.execution.actor replay)
  originalMaterial : m.material (m.message original) = m.execution.authentication.evidence original
  replayMaterial : m.material (m.message replay) = m.execution.authentication.evidence replay
  sameTarget : m.target original = m.target replay
  later : m.before (m.moment original) (m.moment replay)
  replayed : m.message replay = m.message original ∨ m.minorChange (m.message original) (m.message replay)
  sameIdentity : m.execution.authentication.claimed original = m.execution.authentication.claimed replay

theorem captureReplay_with_illegitimateClaim_implies_spoofing
    {m : AuthenticationReplay Site Identity Evidence Actor Message Target Moment} {original replay}
    (h : CaptureReplay m original replay)
    (illegitimate : ∀ identity, m.execution.authentication.claimed replay = some identity →
      ¬ m.execution.legitimate replay (m.execution.actor replay) identity) :
    AuthenticationSpoofing m.execution replay := by
  rcases h.establishment with ⟨applies, feasible, identity, claimed, presentable, established⟩
  exact ⟨applies, feasible, identity, claimed, illegitimate identity claimed, presentable, established⟩

theorem enforcedSufficientAuthentication_excludes_unsupportedReplay
    {m : AuthenticationReplay Site Identity Evidence Actor Message Target Moment} {original replay}
    (sufficient : m.execution.authentication.CheckSufficient replay)
    (enforced : ∀ identity, m.execution.establishes replay identity → m.execution.authentication.check replay = some true)
    (unsupported : ¬ m.execution.authentication.Proven replay) : ¬ CaptureReplay m original replay := by
  intro attack
  rcases attack.establishment with ⟨_, _, identity, _, _, established⟩
  exact sufficientEnforcedAuthentication_excludes_unsupportedEstablishment sufficient enforced unsupported identity established

theorem noCapture_excludes_replay {m : AuthenticationReplay Site Identity Evidence Actor Message Target Moment}
    {original replay} (notCaptured : ¬ m.captured original (m.execution.actor replay)) :
    ¬ CaptureReplay m original replay := fun attack => notCaptured attack.captured

theorem differentTarget_excludes_replay {m : AuthenticationReplay Site Identity Evidence Actor Message Target Moment}
    {original replay} (different : m.target original ≠ m.target replay) :
    ¬ CaptureReplay m original replay := fun attack => different attack.sameTarget

theorem authorizedReuse_excludes_captureReplay
    {m : AuthenticationReplay Site Identity Evidence Actor Message Target Moment} {original replay}
    (authorized : m.replayAuthorized original replay) : ¬ CaptureReplay m original replay :=
  fun attack => attack.unauthorizedReuse authorized

end CWE
