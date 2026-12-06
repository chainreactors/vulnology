/-! An actual received request and the credential included in that same
request. `checks` denotes actual inspection of this credential's expiration
under its approved temporal context, not an admission result or report label.
Unknown observations do not construct a known absence of inspection. -/
namespace CWE

structure CredentialExpirationChecking (Occurrence : Type u) (Credential : Type v) where
  inScope : Occurrence → Prop
  received : Occurrence → Prop
  credential : Occurrence → Option Credential
  checks : Occurrence → Credential → Prop

/-- CWE-1469, Base, Incomplete. Follow the published description's missing
expiration inspection: no expired credential or successful protected effect
is required. Enforcement after an actual inspection is a separate property. -/
def ImproperCheckForCredentialExpiration
    (m : CredentialExpirationChecking Occurrence Credential) (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ m.received occurrence ∧
    ∃ credential, m.credential occurrence = some credential ∧ ¬ m.checks occurrence credential

theorem actualCredentialExpirationChecks_exclude_1469
    {m : CredentialExpirationChecking Occurrence Credential} {occurrence}
    (checked : ∀ credential, m.credential occurrence = some credential → m.checks occurrence credential) :
    ¬ ImproperCheckForCredentialExpiration m occurrence := by
  rintro ⟨_, _, credential, present, absent⟩
  exact absent (checked credential present)

theorem noReceivedCredential_excludes_1469
    {m : CredentialExpirationChecking Occurrence Credential} {occurrence}
    (absent : m.credential occurrence = none) : ¬ ImproperCheckForCredentialExpiration m occurrence := by
  rintro ⟨_, _, _, present, _⟩
  rw [absent] at present
  cases present

theorem unreceivedRequest_excludes_1469
    {m : CredentialExpirationChecking Occurrence Credential} {occurrence}
    (unreceived : ¬ m.received occurrence) : ¬ ImproperCheckForCredentialExpiration m occurrence :=
  fun defect => unreceived defect.2.1

end CWE
