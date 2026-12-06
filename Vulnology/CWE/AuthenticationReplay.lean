import Vulnology.CWE.AuthenticationExecutionModel
import Vulnology.Theories.EventOrder

/-! Capture provenance and reuse of a previously authenticated message.
`minorChange` is an approved message relation, not an attacker assertion.
Capture and event order require evidence; log adjacency is insufficient. -/
namespace CWE

structure AuthenticationReplay (Site : Type u) (Identity : Type v) (Evidence : Type w)
    (Actor : Type x) (Message : Type y) (Target : Type z) (Moment : Type t)
    extends EventOrder.Strict Moment where
  execution : AuthenticationExecution Site Identity Evidence Actor
  message : Site → Message
  material : Message → Evidence
  target : Site → Target
  moment : Site → Moment
  captured : Site → Actor → Prop
  minorChange : Message → Message → Prop
  /-- Approval to reuse this original material in this later occurrence.
  This is independent of identity legitimacy and message equality. -/
  replayAuthorized : Site → Site → Prop

abbrev AuthenticationReplay.AuthenticatedOriginal
    (m : AuthenticationReplay Site Identity Evidence Actor Message Target Moment) (site : Site) : Prop :=
  m.execution.authentication.inScope site ∧ m.execution.authentication.reached site ∧
    m.execution.feasible site ∧ ∃ identity,
      m.execution.authentication.claimed site = some identity ∧
        m.execution.authentication.supports site (m.execution.authentication.evidence site) identity ∧
        m.execution.legitimate site (m.execution.actor site) identity ∧ m.execution.establishes site identity

end CWE
