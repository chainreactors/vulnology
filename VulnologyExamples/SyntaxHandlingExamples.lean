import Vulnology.Mod.SyntaxHandling
import Vulnology.Mod.SpecialElementCardinality
import Vulnology.Mod.SpecialElementConsistency
import Vulnology.Mod.SpecialElementValidity
import Vulnology.CWE.SpecialElementSyntax

/-! Reuse the executable record protocol and its independently approved grammar
limit. Syntax validity, user control and handling outcomes remain separate. -/
namespace CWE.SyntaxHandlingExamples

open NeutralizationExamples (Symbol raw quoted parse elements quoted_preserves_interpretation)

def model (render : List Nat → List Symbol) (maximumRecords : Nat) :=
  (SpecialElementValidityExamples.model render maximumRecords).syntaxHandling

theorem invalid_records : ImproperSyntacticStructureHandling (model raw 1) [7, 0, 8] :=
  invalidSpecialElementHandling_implies_improperSyntacticStructureHandling
    SpecialElementValidityExamples.invalid_record_use

theorem legal_structure_not_failure : ¬ ImproperSyntacticStructureHandling (model raw 2) [7, 0, 8] := by
  rintro ⟨_, _, wire, _, produced, _, invalid, _⟩
  have actual : wire = raw [7, 0, 8] := produced
  subst wire
  apply invalid
  intro outcome interpreted illegal
  exact (by decide : ¬ (2 < (parse (raw [7, 0, 8])).length)) illegal.2

theorem user_control_not_required :
    ImproperSyntacticStructureHandling SpecialElementValidityExamples.noUserControl.syntaxHandling [7, 0, 8] :=
  invalid_records

theorem parse_failure_bad_handling :
    ImproperSyntacticStructureHandling SpecialElementValidityExamples.strictModel.syntaxHandling [7, 0, 8] :=
  invalidSpecialElementHandling_implies_improperSyntacticStructureHandling
    SpecialElementValidityExamples.parse_failure_is_an_outcome

theorem encoded_all_safe (input maximumRecords) :
    ¬ ImproperSyntacticStructureHandling (model quoted maximumRecords) input := by
  apply correctSyntaxHandling_excludes_improperSyntacticStructureHandling
  intro wire outcome produced interpreted _
  subst wire
  subst outcome
  exact congrArg some (quoted_preserves_interpretation input)

def rejecting : SyntaxHandling (List Nat) (List Symbol) (List (List Nat)) :=
  { model raw 1 with
    flow := { (model raw 1).flow with interpret := fun _ outcome => outcome = none }
    intended := fun _ outcome => outcome = none }

theorem correct_rejection_safe (input) : ¬ ImproperSyntacticStructureHandling rejecting input := by
  apply correctSyntaxHandling_excludes_improperSyntacticStructureHandling
  intro wire outcome _ interpreted _
  exact interpreted

theorem other_wire_not_invalid :
    ¬ ImproperSyntacticStructureHandling SpecialElementValidityExamples.invalidOtherWire.syntaxHandling [7, 0, 8] := by
  rintro ⟨_, _, wire, _, produced, _, invalid, _⟩
  have actual : wire = raw [7, 0, 8] := produced
  subst wire
  apply invalid
  intro outcome interpreted other
  cases other

theorem other_outcome_not_invalid :
    ¬ ImproperSyntacticStructureHandling SpecialElementValidityExamples.invalidOtherOutcome.syntaxHandling [7, 0, 8] := by
  rintro ⟨_, _, wire, _, produced, _, invalid, _⟩
  apply invalid
  intro outcome interpreted other
  have present : outcome = some (parse wire) := interpreted
  rw [present] at other
  cases other

theorem invalid_records_violate_boundary : ImproperNeutralization (model raw 1).flow [7, 0, 8] :=
  syntacticStructureHandling_with_safety_binding_implies_improperNeutralization invalid_records (by
    intro outcome safe
    cases outcome with
    | none => exact False.elim safe
    | some meaning => exact congrArg some safe)

end CWE.SyntaxHandlingExamples
