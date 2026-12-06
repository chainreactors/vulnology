import Vulnology.CWE.EffectiveChoice

namespace CWE

/-- Fix the product operation, associated user and all non-cookie inputs. A
setting of none denotes observed absence. An unknown effect or validity
decision is distinct from absence of the cookie. -/
structure CookieOperation (User Setting Input Result : Type) where
  user : User
  cookie : Prop
  critical : Prop
  feasible : Input → Prop
  setting : Input → Option Setting
  performed : Input → Prop
  effect : Input → Option Result
  validFor : User → Option Setting → Option Bool

def CookieOperation.relies (m : CookieOperation U V I X) (actual comparison : I) : Prop :=
  m.setting actual ≠ m.setting comparison ∧ EffectiveChoice.Changes m.feasible m.effect actual comparison

def RelianceOnCookieWithoutUserValidation (m : CookieOperation U V I X) (actual : I) : Prop :=
  m.cookie ∧ m.critical ∧ m.performed actual ∧ m.validFor m.user (m.setting actual) = some false ∧
    ∃ comparison, m.relies actual comparison

theorem CookieOperation.assured {m : CookieOperation U V I X} {actual : I}
    (check : m.performed actual → m.validFor m.user (m.setting actual) = some true) :
    ¬ RelianceOnCookieWithoutUserValidation m actual := by
  rintro ⟨_,_,performed,invalid,_⟩
  rw [check performed] at invalid
  cases invalid

end CWE
