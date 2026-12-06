import Vulnology.CWE.PasswordSettingModel
import Vulnology.CWE.CredentialAcquisitionModel
import Vulnology.CWE.PasswordRecovery

/-! CWE-640, Base, Incomplete. Only forgotten-password mechanisms apply.
The four official technical-nuance mechanisms are explicit disjuncts; a
separate unverified-setting cause also admits authentication implementation
errors without reducing the entry to one token-validation defect. -/
namespace CWE

abbrev WeakPasswordRecovery [DecidableEq Identity] [DecidableEq Actor]
    (m : PasswordRecovery Site Identity Evidence Actor Address Credential Plan) (site : Site) : Prop :=
  m.Applies site ∧
    ((m.setting.changed site ∧ ¬ m.setting.Verified site) ∨ WeakRecoveryQuestion m site ∨
      RecoveryMisdelivery m site ∨ RecoveryResetDenial m site ∨ RecoveryOriginalPasswordSent m site)

theorem recovery_guards_exclude_weakness [DecidableEq Identity] [DecidableEq Actor]
    {m : PasswordRecovery Site Identity Evidence Actor Address Credential Plan} {site}
    (authentication : m.setting.changed site → m.setting.Verified site)
    (question : ¬ WeakRecoveryQuestion m site)
    (recipient : ∀ address material, m.delivered site address material →
      m.recoveryMaterial site (m.setting.target site) material → m.approvedRecipient site (m.setting.target site) address)
    (rate : ¬ RecoveryResetDenial m site)
    (fresh : ∀ address original, m.original site = some (m.setting.target site, original) → ¬ m.delivered site address original) :
    ¬ WeakPasswordRecovery m site := by
  rintro ⟨_, unverified | questionWeak | wrongRecipient | denial | originalSent⟩
  · exact unverified.2 (authentication unverified.1)
  · exact question questionWeak
  · rcases wrongRecipient with ⟨address, material, delivered, recoveryMaterial, unapproved⟩
    exact unapproved (recipient address material delivered recoveryMaterial)
  · exact rate denial
  · rcases originalSent with ⟨address, original, same, delivered⟩
    exact fresh address original same delivered

end CWE
