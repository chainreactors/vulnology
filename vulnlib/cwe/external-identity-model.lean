/-! External identifiers belong to user accounts; proving a login identity,
recognizing a name or happening to control a channel does not itself verify
control of the identifier actually associated with the account. -/
namespace CWE

structure ExternalIdentityVerification (Occurrence : Type u) (Account : Type v)
    (User : Type w) (Identifier : Type x) where
  inScope : Occurrence → Prop
  supportsAccount : Occurrence → Account → Prop
  associated : Occurrence → Account → User → Identifier → Prop
  properlyVerifiesControl : Occurrence → Account → User → Identifier → Prop

variable {Occurrence : Type u} {Account : Type v} {User : Type w} {Identifier : Type x}

/-- CWE-1470, Class, Incomplete. No impersonation, downstream use or actual
absence of control is needed: an actual account association lacks proper
verification of this user's control of this external identifier/channel. -/
def ImproperExternalIdentityVerification
    (m : ExternalIdentityVerification Occurrence Account User Identifier) (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ ∃ account user identifier,
    m.supportsAccount occurrence account ∧ m.associated occurrence account user identifier ∧
      ¬ m.properlyVerifiesControl occurrence account user identifier

theorem verified_associations_exclude_1470
    {m : ExternalIdentityVerification Occurrence Account User Identifier} {occurrence}
    (verified : ∀ account user identifier, m.associated occurrence account user identifier →
      m.properlyVerifiesControl occurrence account user identifier) :
    ¬ ImproperExternalIdentityVerification m occurrence := by
  rintro ⟨_, account, user, identifier, _, actual, absent⟩
  exact absent (verified account user identifier actual)

end CWE
