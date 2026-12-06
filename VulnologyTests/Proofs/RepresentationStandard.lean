import Vulnology.CWE.RepresentationStandard

namespace VulnologyTests.Proofs.RepresentationStandard

theorem case_1093_to_710 : (
open CWE in open PairRepresentation in ∀ m : CodingStandards.Model Study Layout Empty, rule ∈ m.assessment.approved → m.isDevelopmentRule rule → m.assessment.artifact.violation → ImproperAdherenceToCodingStandards m
) :=
CWE.PairRepresentation.approved

theorem case_1093_no_coding_rule : (
open CWE in open PairRepresentation in let s : Study := ⟨.separate,[.flat]⟩; s.violation ∧ ¬ ImproperAdherenceToCodingStandards (CodingStandards.ofDevelopmentRules (⟨s,.design,[]⟩ : Conventions.Assessment _ Layout Empty))
) :=
CWE.PairRepresentation.no_coding_rule

end VulnologyTests.Proofs.RepresentationStandard
