import Vulnology.CWE.GeneratedRuntime
import Vulnology.Mod.CodingStandards

namespace CWE.GeneratedRuntime

/-- The checked development rule must independently prohibit this particular
dependency on the artifact under review. -/
theorem coding_rule {m : GeneratedRuntime A C E} {c : C}
    (coding : CodingStandards.Model A Site Failure) (rule : Conventions.Rule A Site Failure)
    (approved : rule ∈ coding.assessment.approved) (development : coding.isDevelopmentRule rule)
    (binding : ∀ a, RelianceOnRuntimeComponentInGeneratedCode m a c → rule.violated a)
    (dependency : RelianceOnRuntimeComponentInGeneratedCode m coding.assessment.artifact c) :
    ImproperAdherenceToCodingStandards coding := by
  obtain ⟨sites, measured, nonempty⟩ := (Conventions.Rule.violation_iff_successful_nonempty _ _).mp
    (binding _ dependency)
  exact (CodingStandards.violation_requires_approved_coding_rule_and_observed_sites coding).mpr
    ⟨rule, approved, development, sites, measured, nonempty⟩

theorem dependency_without_prohibition :
    ∃ (m : GeneratedRuntime Unit Unit Unit) (coding : CodingStandards.Model Unit Nat Unit),
      RelianceOnRuntimeComponentInGeneratedCode m coding.assessment.artifact () ∧
      ¬ ImproperAdherenceToCodingStandards coding := by
  let m : GeneratedRuntime Unit Unit Unit :=
    ⟨fun _ => True, fun _ => True, fun _ => True, fun _ _ _ => True, fun _ _ _ available => available = true⟩
  let coding : CodingStandards.Model Unit Nat Unit := ⟨⟨(), .sourceCode, []⟩, fun _ => False⟩
  refine ⟨m, coding, ⟨trivial, trivial, trivial, ⟨(), trivial, rfl⟩, ?_⟩,
    CodingStandards.no_development_rules_excludes_attribution (fun _ _ => id)⟩
  intro _ _
  exact Bool.noConfusion

end CWE.GeneratedRuntime
