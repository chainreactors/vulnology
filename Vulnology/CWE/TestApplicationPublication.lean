import Vulnology.CWE.TestApplication
import Vulnology.CWE.FileInformation

namespace CWE.TestApplication

/-- For a sensitive operation, the corresponding source information may describe
its implementation. Access to its callable endpoint never supplies these bytes. -/
theorem to_source {m : Model R A D F V} {r app visitor} {s : SourceInformation R File I V}
    (represents : A → Sum D F → File → I → Prop)
    (located : ∀ member, m.content.SensitiveAt r app member → ∃ file info,
      represents app member file info ∧ s.source file ∧ s.files.content.SensitiveAt r file info)
    (provided : ∀ member file info, represents app member file info →
      m.accessible r app visitor → s.intendedSourceAccess visitor file = some false ∧ s.providesSource r file visitor)
    (bad : InclusionOfSensitiveInformationInTestCode m r app visitor) : SensitiveInformationInSource s r := by
  obtain ⟨_,access,member,classified⟩ := bad
  obtain ⟨file,info,same,source,material⟩ := located member classified
  obtain ⟨intent,published⟩ := provided member file info same access
  exact ⟨file,info,visitor,material,source,intent,published⟩

def unpublished (e : Observation) : SourceInformation Unit Unit (Sum Unit Unit) Unit :=
  ⟨⟨e.model.content,fun _ _ => True,fun _ _ _ => False,fun _ _ => some false,
    fun _ _ => some false,fun _ _ _ _ => False⟩, fun _ => True,fun _ _ => some false,
    fun _ _ _ => False,fun _ _ => False⟩

theorem application_without_source : ∃ e : Observation, e.meaning ∧ ¬ SensitiveInformationInSource (unpublished e) () := by
  refine ⟨⟨true,true,false,true⟩,by decide,?_⟩
  rintro ⟨_, _, _, _, _, _, access⟩
  exact access

end CWE.TestApplication
