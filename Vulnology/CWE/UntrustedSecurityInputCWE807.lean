import Vulnology.CWE.Decision
import Vulnology.CWE.DecisionInput
import Vulnology.CWE.UntrustedSecurityInput

/-! CWE-807, Base, Incomplete. A real feasible input alteration by an
untrusted actor bypasses a security decision that actually uses that input.
No automatic claim about all outside input or a cryptographic primitive. -/
namespace CWE

universe u v w x
variable {Site : Type u} {Field : Type v} {Value : Type w} {Actor : Type x}

abbrev RelianceOnUntrustedInputs (m : UntrustedSecurityInput Site Field Value Actor) (site : Site) : Prop :=
  m.Applies site ∧ ∃ field original, m.CausedBypass site field original

theorem soundSecurityDecision_excludes_untrustedInputBypass
    {m : UntrustedSecurityInput Site Field Value Actor} {site}
    (sound : Decision.Sound (m.permitted site (m.input.actual site))
      (m.input.check site (m.input.actual site))) : ¬ RelianceOnUntrustedInputs m site := by
  rintro ⟨_, _, _, _, _, _, accepted, prohibited, _⟩
  exact prohibited (Decision.sound_accepted_implies_property sound accepted)

theorem independentSecurityInput_excludes_untrustedInputBypass
    {m : UntrustedSecurityInput Site Field Value Actor} {site}
    (independent : ∀ field, ¬ m.input.Depends site field) : ¬ RelianceOnUntrustedInputs m site := by
  rintro ⟨_, field, _, dependent, _⟩
  exact independent field dependent

theorem protectedEffectsEnforced_excludes_untrustedInputBypass
    {m : UntrustedSecurityInput Site Field Value Actor} {site}
    (enforced : m.effect site (m.input.actual site) → m.permitted site (m.input.actual site)) :
    ¬ RelianceOnUntrustedInputs m site := by
  rintro ⟨_, _, _, _, _, _, _, prohibited, effect⟩
  exact prohibited (enforced effect)

end CWE
