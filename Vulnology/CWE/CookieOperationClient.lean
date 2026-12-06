import Vulnology.CWE.CookieOperation
import Vulnology.CWE.ClientTrustModel

namespace CWE.CookieOperation

/-- Importing a user setting does not itself delegate enforcement to a
client. The site's client code and causal server effect must also align. -/
theorem to_client_enforcement {m : CookieOperation U V I X} {i : I} {c : ClientTrust S F W A}
    {site : S} {field : F} (bad : RelianceOnCookieWithoutUserValidation m i)
    (applies : c.security.Applies site) (protects : c.protectsServer site) (code : c.clientCode site field)
    (align : ∀ j, m.relies i j → m.validFor m.user (m.setting i) = some false → ∃ original,
      c.security.CausedBypass site field original ∧ c.clientCheck site original = some false ∧
      c.security.input.check site original = some false ∧ c.clientCheck site (c.security.input.actual site) ≠ some false) :
    ClientSideEnforcementOfServerSideSecurity c site := by
  obtain ⟨_,_,_,invalid,j,change⟩ := bad
  obtain ⟨original,effect,base,check,actual⟩ := align j change invalid
  exact ⟨applies,protects,field,original,code,effect,base,check,actual⟩

end CWE.CookieOperation
