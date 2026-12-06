import Vulnology.CWE.CredentialUse

/-! Feasible attacker acquisition is independent of credential provenance.
The same plan must be feasible in this context and produce the credential
actually used. The approved adversary's resources and acquisition semantics
are host obligations; no hard-coded/default label supplies those proofs. -/
namespace CWE

inductive CredentialAcquisitionMethod where
  | calculate | derive | reuse | guess
  deriving DecidableEq

structure CredentialAcquisition (Site : Type u) (Deployment : Type v)
    (Credential : Type w) (Plan : Type x) where
  use : CredentialUse Site Deployment Credential
  method : Plan → CredentialAcquisitionMethod
  feasible : Site → Plan → Prop
  produces : Site → Plan → Option Credential
  attackerAuthorized : Site → Credential → Prop

abbrev CredentialAcquisition.Obtainable (m : CredentialAcquisition Site Deployment Credential Plan)
    (site : Site) (credential : Credential) : Prop :=
  ¬ m.attackerAuthorized site credential ∧ ∃ plan,
    m.feasible site plan ∧ m.produces site plan = some credential

end CWE
