import Vulnology.CWE.ActiveDebugStandard

namespace VulnologyTests.Proofs.ActiveDebugStandard

theorem case_489_approved_release_rule : (
open CWE in ∀ {L : Type} (m : CodingStandards.Model (DebugRelease L) L Empty), DebugRelease.developmentRule ∈ m.assessment.approved → m.isDevelopmentRule DebugRelease.developmentRule → ActiveDebugCode m.assessment.artifact → ImproperAdherenceToCodingStandards m
) :=
@CWE.DebugRelease.approved_rule

theorem case_489_no_adopted_prohibition : (
open CWE in ∀ {L : Type} (edition : DebugRelease L), ActiveDebugCode edition → ActiveDebugCode edition ∧ ¬ ImproperAdherenceToCodingStandards (CodingStandards.ofDevelopmentRules (⟨edition, .sourceCode, []⟩ : Conventions.Assessment _ L Empty))
) :=
@CWE.DebugRelease.no_approved_rule

end VulnologyTests.Proofs.ActiveDebugStandard
