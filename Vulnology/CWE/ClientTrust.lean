import Vulnology.CWE.UntrustedSecurityInputModel
import Vulnology.CWE.AuthenticationExecutionModel

/-! Independent client/server protection placement. The generic mechanism
may guard authentication, authorization, validation or another server property;
it is not defined as a union of authentication/cookie weakness children. -/
namespace CWE

universe u v w x
variable {Site : Type u} {Field : Type v} {Value : Type w} {Actor : Type x}

structure ClientTrust (Site : Type u) (Field : Type v) (Value : Type w) (Actor : Type x) where
  security : UntrustedSecurityInput Site Field Value Actor
  protectsServer : Site → Prop
  clientCode : Site → Field → Prop
  clientCheck : Site → (Field → Value) → Option Bool

/-- The SAME controlled client-code alteration removes or defeats a normally
effective client protection. The server actually executes the prohibited action. -/
abbrev ClientTrust.BypassedClient (m : ClientTrust Site Field Value Actor)
    (site : Site) (field : Field) (original : Field → Value) : Prop :=
  m.clientCode site field ∧ m.security.CausedBypass site field original ∧
    m.clientCheck site original = some false ∧
    m.security.input.check site original = some false ∧
    m.clientCheck site (m.security.input.actual site) ≠ some false

end CWE
