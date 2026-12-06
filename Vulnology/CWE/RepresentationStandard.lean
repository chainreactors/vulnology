import Vulnology.CWE.PairRepresentation
import Vulnology.Mod.CodingStandards

namespace CWE.PairRepresentation

/-- A project can adopt a development rule that reports the actual feasible,
equivalent and strictly simpler candidate layouts in its approved inventory. -/
def rule : Conventions.Rule Study Layout Empty :=
  Conventions.reportedRule "simplify-internal-representation" .general fun s =>
    s.alternatives.filter fun a => decide (Equivalent s.current a ∧ a.containers < s.current.containers)

theorem approved (m : CodingStandards.Model Study Layout Empty) (selected : rule ∈ m.assessment.approved)
    (development : m.isDevelopmentRule rule) (bad : m.assessment.artifact.violation) :
    ImproperAdherenceToCodingStandards m := by
  obtain ⟨a,available,suitable,smaller⟩ := (Study.violation_iff _).mp bad
  refine ⟨_,selected,development,(Conventions.reportedRule_violated_iff ..).mpr ?_⟩
  exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨available,decide_eq_true ⟨suitable,smaller⟩⟩)

theorem no_coding_rule :
    let s : Study := ⟨.separate,[.flat]⟩
    s.violation ∧ ¬ ImproperAdherenceToCodingStandards
      (CodingStandards.ofDevelopmentRules (⟨s,.design,[]⟩ : Conventions.Assessment _ Layout Empty)) := by
  intro s
  exact ⟨by decide, CodingStandards.no_development_rules_excludes_attribution
    (fun _ h => (List.not_mem_nil h).elim)⟩

end CWE.PairRepresentation
