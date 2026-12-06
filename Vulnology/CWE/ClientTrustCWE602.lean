import Vulnology.CWE.UntrustedSecurityInputModel
import Vulnology.CWE.AuthenticationExecutionModel
import Vulnology.CWE.ClientTrust

/-! CWE-602, Class, Draft. A server protection is delegated to modifiable
client code and a feasible altered client bypasses it. The model covers an
independent full protection property, not a union of existing children. -/
namespace CWE

universe u v w x
variable {Site : Type u} {Field : Type v} {Value : Type w} {Actor : Type x}

abbrev ClientSideEnforcementOfServerSideSecurity (m : ClientTrust Site Field Value Actor) (site : Site) : Prop :=
  m.security.Applies site ∧ m.protectsServer site ∧ ∃ field original, m.BypassedClient site field original

theorem independentlyEnforcedServerProtection_excludes_clientSideEnforcement
    {m : ClientTrust Site Field Value Actor} {site}
    (enforced : m.security.effect site (m.security.input.actual site) →
      m.security.permitted site (m.security.input.actual site)) :
    ¬ ClientSideEnforcementOfServerSideSecurity m site := by
  rintro ⟨_, _, field, original, witness⟩
  rcases witness.2.1 with ⟨_, _, _, _, prohibited, effect⟩
  exact prohibited (enforced effect)

end CWE
