import Vulnology.CWE.CredentialUse

/-! Hard-coded and factory-default provenance are different obligations.
`embedded` binds the actual selected reference to its embedded source, not
merely the existence of another same-value constant in this deployment.
`canReplace` means the administrator can change the credential actually used
at this occurrence without modifying/patching the product. `factory` is the
approved installation value, quantified over every approved same-family
deployment context, including possible installations. No installation count
or taxonomy edge supplies an attacker capability. -/
namespace CWE

structure HardCodedCredential (Site : Type u) (Deployment : Type v) (Credential : Type w) where
  use : CredentialUse Site Deployment Credential
  embedded : Site → Credential → Prop
  canReplace : Site → Credential → Prop

abbrev HardCodedCredential.At (m : HardCodedCredential Site Deployment Credential)
    (site : Site) (credential : Credential) : Prop :=
  m.use.Used site credential ∧ m.embedded site credential ∧ ¬ m.canReplace site credential

structure DefaultCredential (Site : Type u) (Deployment : Type v) (Credential : Type w) where
  use : CredentialUse Site Deployment Credential
  factory : Deployment → Option Credential
  sameFamily : Deployment → Deployment → Prop
  canReplace : Site → Credential → Prop

abbrev DefaultCredential.At (m : DefaultCredential Site Deployment Credential)
    (site : Site) (credential : Credential) : Prop :=
  m.use.Used site credential ∧ m.factory (m.use.deployment site) = some credential ∧
    m.canReplace site credential ∧ ∀ deployment,
      m.sameFamily (m.use.deployment site) deployment → m.factory deployment = some credential

end CWE
