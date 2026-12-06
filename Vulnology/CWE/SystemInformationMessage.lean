import Vulnology.CWE.SystemInformation
import Vulnology.CWE.DisclosureMessage

namespace CWE.DisclosureMessage

theorem system_iff (allow : Bool) (policy : SystemInformation Unit Nat Nat System Level) :
    ExposureOfSensitiveSystemInformation (model allow) policy () ↔ allow = false ∧
      ∃ system recipientLevel productLevel, policy.systemData () 8421 system ∧
        policy.accessLevel () system 7 = some recipientLevel ∧
        policy.accessLevel () system (policy.product ()) = some productLevel ∧ recipientLevel ≠ productLevel := by
  unfold ExposureOfSensitiveSystemInformation
  simp only [disclosure_iff, Option.some.injEq]

end CWE.DisclosureMessage
