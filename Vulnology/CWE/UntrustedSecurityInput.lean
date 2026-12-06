import Vulnology.CWE.Decision
import Vulnology.CWE.DecisionInput

/-! Security decisions over an actual editable input. Approved entitlement,
actor capability, modification and real protected effects are independent host
facts. DecisionInput supplies feasible same-context alternatives and actual
value dependence; untrusted origin alone is not a bypass. -/
namespace CWE

universe u v w x
variable {Site : Type u} {Field : Type v} {Value : Type w} {Actor : Type x}

structure UntrustedSecurityInput (Site : Type u) (Field : Type v) (Value : Type w) (Actor : Type x) where
  input : DecisionInput Site Field Value
  required : Site → Prop
  actor : Site → Actor
  untrusted : Site → Actor → Prop
  canModify : Site → Actor → (Field → Value) → (Field → Value) → Prop
  modified : Site → Actor → (Field → Value) → (Field → Value) → Prop
  permitted : Site → (Field → Value) → Prop
  effect : Site → (Field → Value) → Prop

abbrev UntrustedSecurityInput.Applies (m : UntrustedSecurityInput Site Field Value Actor) (site : Site) : Prop :=
  m.input.Applies site ∧ m.required site

/-- The original and actual changed input belong to one fixed occurrence,
actor, target and server context. Merely constructing another value is not
proof of attacker capability or an actual modification. -/
abbrev UntrustedSecurityInput.Altered (m : UntrustedSecurityInput Site Field Value Actor)
    (site : Site) (field : Field) (original : Field → Value) : Prop :=
  m.input.feasible site original ∧ m.input.canSupply site (m.input.actual site) ∧
    m.input.SameExcept site field original ∧ original field ≠ m.input.actual site field ∧
    m.untrusted site (m.actor site) ∧
    m.canModify site (m.actor site) original (m.input.actual site) ∧
    m.modified site (m.actor site) original (m.input.actual site)

abbrev UntrustedSecurityInput.Bypass (m : UntrustedSecurityInput Site Field Value Actor) (site : Site) : Prop :=
  m.input.check site (m.input.actual site) = some true ∧
    ¬ m.permitted site (m.input.actual site) ∧ m.effect site (m.input.actual site)

/-- The alteration either changes a previous rejection into acceptance or
turns approved original material into unacceptable material. A decision must
also actually depend on this same field; inert diagnostic inputs do not count. -/
abbrev UntrustedSecurityInput.CausedBypass (m : UntrustedSecurityInput Site Field Value Actor)
    (site : Site) (field : Field) (original : Field → Value) : Prop :=
  m.input.Depends site field ∧ m.Altered site field original ∧
    (m.input.check site original = some false ∨ m.permitted site original) ∧ m.Bypass site

end CWE
