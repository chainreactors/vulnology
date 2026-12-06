import Vulnology.CWE.SystemInformationMessage

namespace VulnologyTests.Proofs.SystemInformationMessage

theorem case_497_same_level_parent_only : (
open CWE CWE.DisclosureMessage CWE.InformationExposureRuntime CWE.InformationExposureExamples in ∃ p : SystemInformation Unit Nat Nat Nat Nat, ExposureOfSensitiveInformation (model false) () ∧ ¬ ExposureOfSensitiveSystemInformation (model false) p ()
) :=
open CWE CWE.DisclosureMessage CWE.InformationExposureRuntime CWE.InformationExposureExamples in 
by let p : SystemInformation Unit Nat Nat Nat Nat := ⟨fun _ i s => i = 8421 ∧ s = 1, fun _ => 3, fun _ _ _ => some 2⟩; exact ⟨p, (disclosure_iff false (fun _ _ a => a = some false)).mpr rfl, SystemInformation.equal_access_excludes (fun _ _ _ _ => rfl)⟩

end VulnologyTests.Proofs.SystemInformationMessage
