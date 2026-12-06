import Vulnology.CWE.VirtualFileName

namespace VulnologyTests.Proofs.VirtualFileName

theorem case_66_to_706 : (
open CWE in ∀ {O N D R H : Type} {m : VirtualFileName O N D R H} {o : O}, ImproperHandlingOfFileNamesThatIdentifyVirtualResources m o → (∀ n r h, m.failure o n r h → m.reference.uses o n r) → (∀ n r h, m.failure o n r h → ¬ m.reference.intended o r) → IncorrectlyResolvedReference m.reference o
) :=
fun bad used outside => CWE.VirtualFileName.to_incorrect_resolution bad used outside

theorem case_66_unknown_is_not_observed_omission : (
open CWE in ∀ {O N D R H : Type} {m : VirtualFileName O N D R H} {o : O}, (∀ n h, ¬ m.observed o n h) → ¬ ImproperHandlingOfFileNamesThatIdentifyVirtualResources m o
) :=
by
  intro O N D R H m o unknown bad
  obtain ⟨n,_,h,_,_,_,_,seen,_⟩ := bad
  exact unknown n h seen

end VulnologyTests.Proofs.VirtualFileName
