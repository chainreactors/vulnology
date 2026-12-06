import Vulnology.CWE.TestApplicationPublication

namespace VulnologyTests.Proofs.TestApplicationPublication

theorem case_531_source_delivery : (
open CWE CWE.TestApplication in ∀ {R A D F V File I : Type} {m : Model R A D F V} {r app visitor} {s : SourceInformation R File I V} (represents : A → Sum D F → File → I → Prop), (∀ member, m.content.SensitiveAt r app member → ∃ file info, represents app member file info ∧ s.source file ∧ s.files.content.SensitiveAt r file info) → (∀ member file info, represents app member file info → m.accessible r app visitor → s.intendedSourceAccess visitor file = some false ∧ s.providesSource r file visitor) → InclusionOfSensitiveInformationInTestCode m r app visitor → SensitiveInformationInSource s r
) :=
by intro R A D F V File I m r app visitor s represents located provided bad; exact CWE.TestApplication.to_source represents located provided bad

theorem case_531_access_without_publication : (
open CWE CWE.TestApplication in ∃ e : Observation, e.meaning ∧ ¬ SensitiveInformationInSource (unpublished e) ()
) :=
CWE.TestApplication.application_without_source

end VulnologyTests.Proofs.TestApplicationPublication
