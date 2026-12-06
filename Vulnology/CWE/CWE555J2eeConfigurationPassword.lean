import Vulnology.CWE.StorageMediumModel
import Vulnology.CWE.CWE13AspnetConfigurationPassword

/-! CWE-555, Variant / Draft. Java syntax or a properties filename does not
establish J2EE applicability. Actual platform role and plaintext configuration
storage suffice; an observed or potential file reader is not an extra premise. -/
namespace CWE

abbrev J2EEPlaintextPasswordInConfiguration
    (m : PasswordConfiguration Occurrence Information Carrier Resource Channel)
    (frameworks : PasswordConfigurationFrameworks Occurrence Resource)
    (occurrence : Occurrence) : Prop :=
  ∃ carrier resource, m.PlaintextAt occurrence carrier resource ∧ frameworks.j2ee occurrence resource

theorem j2eeConfiguration_implies_plaintextConfiguration
    {m : PasswordConfiguration Occurrence Information Carrier Resource Channel}
    {frameworks : PasswordConfigurationFrameworks Occurrence Resource} {occurrence}
    (bad : J2EEPlaintextPasswordInConfiguration m frameworks occurrence) :
    PlaintextPasswordConfiguration m occurrence := by
  obtain ⟨carrier, resource, plaintext, _⟩ := bad
  exact ⟨carrier, resource, plaintext⟩

end CWE
