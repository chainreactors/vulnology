import Vulnology.CWE.Decision
import Vulnology.CWE.PasswordRequirements

/-! CWE-521, Base. The effective requirements permit an eligible password
that fails the independently approved strength policy. An actual choice,
successful guessing, or a deployed weak password is not required. -/
namespace CWE

abbrev WeakPasswordRequirements (m : PasswordRequirements Site Password) (site : Site) : Prop :=
  m.inScope site ∧ m.reached site ∧ m.required site ∧ ∃ password,
    m.eligible site password ∧ m.allows site password = true ∧ ¬ m.strong site password

theorem enforcedPasswordStrength_excludes_weakRequirements
    {m : PasswordRequirements Site Password} {site} (enforced : m.EnforcesStrength site) :
    ¬ WeakPasswordRequirements m site := by
  rintro ⟨_, _, _, password, eligible, accepted, weak⟩
  exact weak (Decision.sound_accepted_implies_property (enforced password eligible) (by rw [accepted]))

end CWE
