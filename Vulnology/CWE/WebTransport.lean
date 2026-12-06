import Vulnology.Theories.Material
import Vulnology.CWE.ServletGuarantee

namespace CWE.WebTransport

inductive Outcome where | notDelivered | clear | integrityOnly | encryptedTransport
  deriving DecidableEq, Lean.FromJson

def Outcome.unencrypted : Outcome → Bool
  | .clear | .integrityOnly => true
  | .notDelivered | .encryptedTransport => false

structure Exchange where
  enterpriseApplication : Bool
  throughConfiguration : Bool
  outcome : Outcome
  payloadEncrypted : Bool

end CWE.WebTransport

namespace CWE

def J2EETransmissionWithoutEncryption (e : WebTransport.Exchange) : Prop :=
  e.enterpriseApplication = true ∧ e.throughConfiguration = true ∧ e.outcome.unencrypted = true ∧ e.payloadEncrypted = false

instance (e : WebTransport.Exchange) : Decidable (J2EETransmissionWithoutEncryption e) := by
  unfold J2EETransmissionWithoutEncryption
  infer_instance

end CWE
