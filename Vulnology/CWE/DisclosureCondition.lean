import Vulnology.CWE.InformationExposure

namespace CWE.InformationExposure

/-- Select actual disclosures by a policy on the recipient, information and
authorization for that very pair. A host can specialize the policy per occurrence. -/
def DisclosesWhere (m : InformationExposure O A I R) (o : O)
    (condition : R → I → Option Bool → Prop) : Prop :=
  ∃ artifact information actor, m.content.SensitiveAt o artifact information ∧
    m.obtainable o artifact actor information ∧ condition actor information (m.authorization actor information)

theorem exposure_of_denial {m : InformationExposure O A I R} {o} {condition}
    (disclosed : m.DisclosesWhere o condition)
    (denial : ∀ actor info, condition actor info (m.authorization actor info) → m.authorization actor info = some false) :
    ExposureOfSensitiveInformation m o := by
  obtain ⟨artifact, info, actor, sensitive, obtained, cause⟩ := disclosed
  exact ⟨artifact, info, actor, sensitive, obtained, denial _ _ cause⟩

theorem excludes_of_no_sensitive_content {m : InformationExposure O A I R} {o}
    (safe : ∀ artifact info, ¬ m.content.SensitiveAt o artifact info) (condition) :
    ¬ m.DisclosesWhere o condition :=
  fun ⟨artifact, info, _, present, _, _⟩ => safe artifact info present

end CWE.InformationExposure
