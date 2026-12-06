import Vulnology.CWE.ActiveDebugCode
import Vulnology.Mod.CodingStandards

namespace CWE.DebugRelease

variable {L : Type}

def developmentRule : Conventions.Rule (DebugRelease L) L Empty :=
  Conventions.reportedRule "disable debugging code before release" .general locations

theorem approved_rule (m : CodingStandards.Model (DebugRelease L) L Empty)
    (approved : developmentRule ∈ m.assessment.approved)
    (coding : m.isDevelopmentRule developmentRule)
    (found : ActiveDebugCode m.assessment.artifact) : ImproperAdherenceToCodingStandards m := by
  refine ⟨developmentRule, approved, coding, (Conventions.reportedRule_violated_iff ..).mpr ?_⟩
  intro empty
  simp [ActiveDebugCode, empty] at found

theorem no_approved_rule (edition : DebugRelease L) (found : ActiveDebugCode edition) :
    ActiveDebugCode edition ∧ ¬ ImproperAdherenceToCodingStandards
      (CodingStandards.ofDevelopmentRules (⟨edition, .sourceCode, []⟩ : Conventions.Assessment _ L Empty)) :=
  ⟨found, CodingStandards.no_development_rules_excludes_attribution (fun _ h => (List.not_mem_nil h).elim)⟩

end CWE.DebugRelease
