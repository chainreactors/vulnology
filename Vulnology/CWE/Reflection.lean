import Vulnology.CWE.ReflectionRoles
import Vulnology.CWE.AuthenticationExecutionModel
import Vulnology.Theories.EventOrder

/-! Actual mutual-authentication occurrences and their data-source edges.
An oracle query originates from the first connection's challenge, its response
comes from that query, and the first connection consumes that returned value.
Equal nonces alone establish none of these causal relations. -/
namespace CWE

structure AuthenticationReflection (Site : Type u) (Identity : Type v) (Actor : Type w)
    (Connection : Type x) (Key : Type y) (Challenge : Type z) (Response : Type a)
    (Target : Type b) (Moment : Type c) extends EventOrder.Strict Moment where
  execution : AuthenticationExecution Site Identity (Option Response) Actor
  issued : Site → Prop
  role : Site → ReflectionRole
  connection : Site → Connection
  target : Site → Target
  key : Site → Key
  challenge : Site → Challenge
  response : Site → Option Response
  source : Site → Option Site
  pending : Site → Option Site
  moment : Site → Moment
  canQuery : Site → Actor → Prop
  observed : Site → Actor → Response → Prop
  knowsKey : Actor → Key → Prop
  trusted : Target → Identity → Key → Prop
  keyed : ReflectionDirection → Key → Challenge → Response → Prop

end CWE
