import Vulnology.CWE.DecisionInput

/-! CWE-291, Variant. IP-address data effectively participates in an actual
authentication decision. This definition does not assert that an attacker can
spoof that address, obtain credentials or establish an illegitimate identity. -/
namespace CWE

structure IPAuthentication (Site : Type u) (Field : Type v) (Value : Type w) where
  input : DecisionInput Site Field Value
  authenticates : Site → Prop
  isIPAddress : Field → Prop

abbrev IPAddressAuthentication (m : IPAuthentication Site Field Value) (site : Site) : Prop :=
  m.input.Applies site ∧ m.authenticates site ∧
    ∃ field, m.isIPAddress field ∧ m.input.Depends site field

theorem authenticationIndependentOfIP_excludes_ipReliance
    {m : IPAuthentication Site Field Value} {site}
    (independent : ∀ field, m.isIPAddress field → ¬ m.input.Depends site field) :
    ¬ IPAddressAuthentication m site := by
  rintro ⟨_, _, field, address, dependent⟩
  exact independent field address dependent

end CWE
