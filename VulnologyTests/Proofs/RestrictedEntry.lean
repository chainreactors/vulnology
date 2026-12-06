import Vulnology.CWE.RestrictedEntry

namespace VulnologyTests.Proofs.RestrictedEntry

theorem case_424_entry_policy : (
open CWE CWE.RestrictedPaths in ∀ (req : AuthenticationProtocol.Request) (entitled : Prop), ImproperProtectionOfAlternatePath (Entry.model AuthenticationPathExamples.repaired req entitled) ↔ (req.identityRequired = true ∨ req.costly = true) ∧ AuthenticationProtocol.valid req ∧ ¬ entitled
) :=
open CWE.RestrictedPaths in Entry.checked_iff

end VulnologyTests.Proofs.RestrictedEntry
