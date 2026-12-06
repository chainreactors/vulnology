import Vulnology.CWE.Decision
import Vulnology.CWE.DecisionInput
import Vulnology.CWE.UntrustedSecurityInputCWE807

/-! CWE-784, Variant, Draft. Cookie existence/value used by the same
protection, without ensuring validity for the associated user and target.
Cookie attributes, signed-looking labels and other client fields are separate. -/
namespace CWE

universe u v w x y z t
variable {Site : Type u} {Field : Type v} {Value : Type w} {Actor : Type x}
variable {Cookie : Type y} {User : Type z} {Target : Type t}

structure CookieSecurityDecision (Site : Type u) (Field : Type v) (Value : Type w) (Actor : Type x)
    (Cookie : Type y) (User : Type z) (Target : Type t) where
  security : UntrustedSecurityInput Site Field Value Actor
  cookieField : Site → Field → Prop
  user : Site → User
  target : Site → Target
  cookie : Site → (Field → Value) → Option Cookie
  validFor : Site → Option Cookie → User → Target → Prop
  validation : Site → (Field → Value) → Option Bool

abbrev CookieSecurityDecision.Valid (m : CookieSecurityDecision Site Field Value Actor Cookie User Target)
    (site : Site) : Prop :=
  m.validFor site (m.cookie site (m.security.input.actual site)) (m.user site) (m.target site)

abbrev RelianceOnCookiesWithoutValidation
    (m : CookieSecurityDecision Site Field Value Actor Cookie User Target) (site : Site) : Prop :=
  m.security.Applies site ∧ ∃ field original,
    m.cookieField site field ∧ m.security.CausedBypass site field original ∧ ¬ m.Valid site

theorem validatedCookieEffects_exclude_cookieReliance
    {m : CookieSecurityDecision Site Field Value Actor Cookie User Target} {site}
    (sound : Decision.Sound (m.Valid site) (m.validation site (m.security.input.actual site)))
    (enforced : m.security.effect site (m.security.input.actual site) →
      m.validation site (m.security.input.actual site) = some true) :
    ¬ RelianceOnCookiesWithoutValidation m site := by
  rintro ⟨_, field, original, _, change, invalid⟩
  rcases change with ⟨_, _, _, _, _, effect⟩
  exact invalid (Decision.sound_accepted_implies_property sound (enforced effect))

theorem cookieReliance_supplies_untrustedInputWitness
    {m : CookieSecurityDecision Site Field Value Actor Cookie User Target} {site}
    (weak : RelianceOnCookiesWithoutValidation m site) : RelianceOnUntrustedInputs m.security site := by
  rcases weak with ⟨applies, field, original, _, changed, _⟩
  exact ⟨applies, field, original, changed⟩

end CWE
