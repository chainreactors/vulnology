import Vulnology.CWE.CookieSecurityModel
import Vulnology.CWE.CWE732CriticalResourcePermissions

namespace CWE.CookieSecurity

structure ReadAssignment (O Request Cookie Context I SameSite Actor : Type) where
  target : O → Cookie
  installed : O → CookieEvent Request Cookie Context I SameSite → Prop
  critical : Cookie → Prop
  scriptAccess : O → Actor → Cookie → Prop
  intended : O → Actor → Cookie → Prop

def readPermissions {O Request Cookie Context I SameSite Actor : Type}
    (m : CookieSecurity O Request Cookie Context I SameSite)
    (policy : ReadAssignment O Request Cookie Context I SameSite Actor) : CriticalPermissions O Actor Cookie Unit where
  assignment := {
    inScope := m.inScope
    occurred := fun o => ∃ event, m.Applies o event ∧ event.cookie = policy.target o ∧ policy.installed o event
    target := policy.target
    phase := fun _ => .runtime
    intended := fun o actor cookie _ => policy.intended o actor cookie
    actual := fun o actor cookie _ => ∃ event, m.Applies o event ∧ policy.installed o event ∧ event.cookie = cookie ∧
      event.attributes.httpOnly = false ∧ policy.scriptAccess o actor cookie }
  critical := policy.critical
  readOrModify _ := True

theorem cookieSettingGrantsUnintendedRead :
    ∀ {O Request Cookie Context I SameSite Actor : Type}
      {m : CookieSecurity O Request Cookie Context I SameSite}
      {policy : ReadAssignment O Request Cookie Context I SameSite Actor} {o : O},
    SensitiveCookieWithoutHttpOnly m o →
    (∀ event, m.SensitiveUse o event → event.attributes.httpOnly = false → event.cookie = policy.target o ∧
      policy.installed o event ∧ policy.critical event.cookie ∧
      ∃ actor, policy.scriptAccess o actor event.cookie ∧ ¬ policy.intended o actor event.cookie) →
    IncorrectCriticalResourcePermissions (m.readPermissions policy) o := by
  intro O Request Cookie Context I SameSite Actor m policy o defect bind
  obtain ⟨event, use, missing⟩ := defect
  obtain ⟨target, installed, critical, actor, accessible, unintended⟩ := bind event use missing
  rw [target] at critical accessible unintended
  exact ⟨use.1.1, ⟨event, use.1, target, installed⟩, critical, actor, (), trivial,
    ⟨event, use.1, installed, target, missing, accessible⟩, unintended⟩

end CWE.CookieSecurity
