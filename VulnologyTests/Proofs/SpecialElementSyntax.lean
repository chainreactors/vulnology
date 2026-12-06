import Vulnology.Mod.SpecialElementSyntax

namespace VulnologyTests.Proofs.SpecialElementSyntax

theorem syntax_handling_invalid_records : (
CWE.ImproperSyntacticStructureHandling (CWE.SyntaxHandlingExamples.model CWE.NeutralizationExamples.raw 1) [7, 0, 8]
) :=
CWE.SyntaxHandlingExamples.invalid_records

theorem syntax_handling_legal_structure : (
¬ CWE.ImproperSyntacticStructureHandling (CWE.SyntaxHandlingExamples.model CWE.NeutralizationExamples.raw 2) [7, 0, 8]
) :=
CWE.SyntaxHandlingExamples.legal_structure_not_failure

theorem syntax_handling_user_control_not_required : (
CWE.ImproperSyntacticStructureHandling CWE.SpecialElementValidityExamples.noUserControl.syntaxHandling [7, 0, 8]
) :=
CWE.SyntaxHandlingExamples.user_control_not_required

theorem syntax_handling_parse_failure : (
CWE.ImproperSyntacticStructureHandling CWE.SpecialElementValidityExamples.strictModel.syntaxHandling [7, 0, 8]
) :=
CWE.SyntaxHandlingExamples.parse_failure_bad_handling

theorem syntax_handling_encoded_all : (
∀ input maximumRecords, ¬ CWE.ImproperSyntacticStructureHandling (CWE.SyntaxHandlingExamples.model CWE.NeutralizationExamples.quoted maximumRecords) input
) :=
CWE.SyntaxHandlingExamples.encoded_all_safe

theorem syntax_handling_correct_rejection : (
∀ input, ¬ CWE.ImproperSyntacticStructureHandling CWE.SyntaxHandlingExamples.rejecting input
) :=
CWE.SyntaxHandlingExamples.correct_rejection_safe

theorem syntax_handling_other_wire : (
¬ CWE.ImproperSyntacticStructureHandling CWE.SpecialElementValidityExamples.invalidOtherWire.syntaxHandling [7, 0, 8]
) :=
CWE.SyntaxHandlingExamples.other_wire_not_invalid

theorem syntax_handling_other_outcome : (
¬ CWE.ImproperSyntacticStructureHandling CWE.SpecialElementValidityExamples.invalidOtherOutcome.syntaxHandling [7, 0, 8]
) :=
CWE.SyntaxHandlingExamples.other_outcome_not_invalid

theorem syntax_handling_bound_neutralization : (
CWE.ImproperNeutralization (CWE.SyntaxHandlingExamples.model CWE.NeutralizationExamples.raw 1).flow [7, 0, 8]
) :=
CWE.SyntaxHandlingExamples.invalid_records_violate_boundary

theorem syntax_handling_missing_bridge : (
∀ {Input Wire Meaning : Type} {m : CWE.SpecialElementCardinality Input Wire Meaning} {input}, CWE.ImproperMissingSpecialElementHandling m input → CWE.ImproperSyntacticStructureHandling m.missingSyntax input
) :=
CWE.missingSpecialElementHandling_implies_improperSyntacticStructureHandling

theorem syntax_handling_additional_bridge : (
∀ {Input Wire Meaning : Type} {m : CWE.SpecialElementCardinality Input Wire Meaning} {input}, CWE.ImproperAdditionalSpecialElementHandling m input → CWE.ImproperSyntacticStructureHandling m.additionalSyntax input
) :=
CWE.additionalSpecialElementHandling_implies_improperSyntacticStructureHandling

theorem syntax_handling_inconsistent_bridge : (
∀ {Input Wire Meaning Token : Type} {m : CWE.SpecialElementConsistency Input Wire Meaning Token} {input}, CWE.ImproperInconsistentSpecialElementHandling m input → CWE.ImproperSyntacticStructureHandling m.syntaxHandling input
) :=
CWE.inconsistentSpecialElementHandling_implies_improperSyntacticStructureHandling

theorem syntax_handling_invalid_use_bridge : (
∀ {Input Wire Meaning : Type} {m : CWE.SpecialElementValidity Input Wire Meaning} {input}, CWE.ImproperInvalidSpecialElementHandling m input → CWE.ImproperSyntacticStructureHandling m.syntaxHandling input
) :=
CWE.invalidSpecialElementHandling_implies_improperSyntacticStructureHandling

theorem case_166_to_159_external_input : (
open CWE in ∀ {I W M : Type} (m : SpecialElementCardinality I W M) (input : I), ImproperInvalidSpecialElementHandling (m.observed.validity (fun input uses => (m.rule input).Missing uses)) input ↔ m.observed.elements.externallyInfluenced input ∧ ImproperMissingSpecialElementHandling m input
) :=
fun m input => m.observed.invalidUse_iff (fun input uses => (m.rule input).Missing uses) input

theorem case_166_trusted_input_preserves_observed_defect : (
open CWE in ∀ {I W M : Type} (m : SpecialElementCardinality I W M) (input : I), ImproperMissingSpecialElementHandling m input → let trusted := {m.observed with elements := {m.observed.elements with externallyInfluenced := fun _ => False}}
  trusted.Failure (fun input uses => (m.rule input).Missing uses) input ∧ ¬ ImproperInvalidSpecialElementHandling (trusted.validity (fun input uses => (m.rule input).Missing uses)) input
) :=
fun _ _ failure => ⟨failure, fun invalid => invalid.2.2.1⟩

theorem case_167_to_159_external_input : (
open CWE in ∀ {I W M : Type} (m : SpecialElementCardinality I W M) (input : I), ImproperInvalidSpecialElementHandling (m.observed.validity (fun input uses => (m.rule input).Additional uses)) input ↔ m.observed.elements.externallyInfluenced input ∧ ImproperAdditionalSpecialElementHandling m input
) :=
fun m input => m.observed.invalidUse_iff (fun input uses => (m.rule input).Additional uses) input

theorem case_167_trusted_input_preserves_observed_defect : (
open CWE in ∀ {I W M : Type} (m : SpecialElementCardinality I W M) (input : I), ImproperAdditionalSpecialElementHandling m input → let trusted := {m.observed with elements := {m.observed.elements with externallyInfluenced := fun _ => False}}
  trusted.Failure (fun input uses => (m.rule input).Additional uses) input ∧ ¬ ImproperInvalidSpecialElementHandling (trusted.validity (fun input uses => (m.rule input).Additional uses)) input
) :=
fun _ _ failure => ⟨failure, fun invalid => invalid.2.2.1⟩

theorem case_168_to_159_external_input : (
open CWE in ∀ {I W M T : Type} (m : SpecialElementConsistency I W M T) (input : I), ImproperInvalidSpecialElementHandling (m.observed.validity (m.Defect)) input ↔ m.observed.elements.externallyInfluenced input ∧ ImproperInconsistentSpecialElementHandling m input
) :=
fun m input => m.observed.invalidUse_iff (m.Defect) input

theorem case_168_trusted_input_preserves_observed_defect : (
open CWE in ∀ {I W M T : Type} (m : SpecialElementConsistency I W M T) (input : I), ImproperInconsistentSpecialElementHandling m input → let trusted := {m.observed with elements := {m.observed.elements with externallyInfluenced := fun _ => False}}
  trusted.Failure (m.Defect) input ∧ ¬ ImproperInvalidSpecialElementHandling (trusted.validity (m.Defect)) input
) :=
fun _ _ failure => ⟨failure, fun invalid => invalid.2.2.1⟩

end VulnologyTests.Proofs.SpecialElementSyntax
