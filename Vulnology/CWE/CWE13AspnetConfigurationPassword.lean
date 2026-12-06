import Vulnology.CWE.StorageMediumModel
import Vulnology.CWE.CWE260PasswordInConfiguration

/-! CWE-13, Variant / Draft. Bind the actual ASP.NET configuration resource
and its actual plaintext password. The conditional consequence for a file
reader does not require an observed read, successful login or existing reader. -/
namespace CWE

abbrev AspNetPlaintextPasswordInConfiguration
    (m : PasswordConfiguration Occurrence Information Carrier Resource Channel)
    (frameworks : PasswordConfigurationFrameworks Occurrence Resource)
    (occurrence : Occurrence) : Prop :=
  ∃ carrier resource, m.PlaintextAt occurrence carrier resource ∧ frameworks.aspNet occurrence resource

theorem aspNetConfiguration_implies_plaintextConfiguration
    {m : PasswordConfiguration Occurrence Information Carrier Resource Channel}
    {frameworks : PasswordConfigurationFrameworks Occurrence Resource} {occurrence}
    (bad : AspNetPlaintextPasswordInConfiguration m frameworks occurrence) :
    PlaintextPasswordConfiguration m occurrence := by
  obtain ⟨carrier, resource, plaintext, _⟩ := bad
  exact ⟨carrier, resource, plaintext⟩

end CWE
