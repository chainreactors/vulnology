import Vulnology.CWE.Decision

/-! Password-selection requirements, distinct from a password actually used.
The host approves the eligible domain and context-specific strength policy.
Length, password type and an algorithm label alone do not prove strength. -/
namespace CWE

structure PasswordRequirements (Site : Type u) (Password : Type v) where
  inScope : Site → Prop
  reached : Site → Prop
  required : Site → Prop
  eligible : Site → Password → Prop
  allows : Site → Password → Bool
  strong : Site → Password → Prop

abbrev PasswordRequirements.EnforcesStrength (m : PasswordRequirements Site Password) (site : Site) : Prop :=
  ∀ password, m.eligible site password → Decision.Sound (m.strong site password) (some (m.allows site password))

end CWE
