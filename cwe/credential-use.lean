/-! One actual credential use. The credential, deployment, purpose and effect
belong to the SAME occurrence. Checking an inbound reference is a use even
when the supplied password is rejected. Mere storage or a dead literal is not.
The host approves these facts; a runtime provenance label is not evidence of
where a credential came from. -/
namespace CWE

inductive CredentialKind where
  | password | cryptographicKey | other
  deriving DecidableEq

inductive CredentialPurpose where
  | inboundAuthentication | outboundAuthentication | cryptographicOperation
  deriving DecidableEq

structure CredentialUse (Site : Type u) (Deployment : Type v) (Credential : Type w) where
  inScope : Site → Prop
  reached : Site → Prop
  deployment : Site → Deployment
  credential : Site → Option Credential
  kind : Credential → CredentialKind
  purpose : Site → CredentialPurpose
  uses : Site → Credential → Prop
  potentiallyCritical : Site → Prop

abbrev CredentialUse.Used (m : CredentialUse Site Deployment Credential)
    (site : Site) (credential : Credential) : Prop :=
  m.inScope site ∧ m.reached site ∧ m.credential site = some credential ∧ m.uses site credential

abbrev CredentialUse.Authenticates (m : CredentialUse Site Deployment Credential) (site : Site) : Prop :=
  m.purpose site = .inboundAuthentication ∨ m.purpose site = .outboundAuthentication

end CWE
