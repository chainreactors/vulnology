import Vulnology.CWE.ActiveDebugCode
import Vulnology.CWE.InformationExposure

namespace CWE.DebugRelease

/-- In this one-site edition, the occurrence inserts its one content item at the
included debugging location. Release and sensitivity remain independent facts. -/
def contentInsertion (edition : DebugRelease Unit) (sensitive : Bool) : InformationInsertion Unit Unit Unit :=
  ⟨⟨fun _ => True, fun _ _ => True, fun _ _ => True, fun _ => sensitive = true⟩,
    fun _ _ => False, fun _ _ => False,
    fun _ location => ∃ site ∈ edition.sites, site.location = location ∧ site.debugging = true⟩

theorem released_counter_without_sensitive_content :
    ∃ edition : DebugRelease Unit, ActiveDebugCode edition ∧
      ¬ SensitiveInformationInDebuggingCode (contentInsertion edition false) () := by
  refine ⟨⟨true, [⟨(), true, false, true⟩]⟩, rfl, ?_⟩
  rintro ⟨_, _, ⟨_, _, _, sensitive⟩, _⟩
  exact Bool.noConfusion sensitive

theorem inserted_content_in_unreleased_edition :
    ∃ edition : DebugRelease Unit, SensitiveInformationInDebuggingCode (contentInsertion edition true) () ∧
      ¬ ActiveDebugCode edition := by
  let site : DebugSite Unit := ⟨(), true, false, false⟩
  exact ⟨⟨false, [site]⟩, ⟨(), (), ⟨trivial, trivial, trivial, rfl⟩, ⟨site, by simp, rfl, rfl⟩⟩, by decide⟩

end CWE.DebugRelease
