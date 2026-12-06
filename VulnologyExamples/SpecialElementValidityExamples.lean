import VulnologyExamples.NeutralizationExamples
import Vulnology.CWE.CWE159InvalidSpecialElementUse

/-! The existing executable record protocol can allow one or several records.
Syntactic invalidity, unintended interpretation and user influence are checked
independently. No new parser or language-specific assumption is introduced. -/
namespace CWE.SpecialElementValidityExamples

open NeutralizationExamples

def model (render : List Nat → List Symbol) (maximumRecords : Nat) :
    SpecialElementValidity (List Nat) (List Symbol) (List (List Nat)) where
  elements := elements render
  invalidUse := fun _ wire outcome => outcome = some (parse wire) ∧ maximumRecords < (parse wire).length

theorem invalid_record_use : ImproperInvalidSpecialElementHandling (model raw 1) [7, 0, 8] := by
  refine ⟨trivial, trivial, trivial, raw [7, 0, 8], some [[7], [8]], ?_, rfl, by decide⟩
  change SpecialElementChange (elements raw) [7, 0, 8] (raw [7, 0, 8]) (some [[7], [8]])
  exact ⟨rfl, by decide, rfl, by decide⟩

theorem legal_syntax_can_still_change_interpretation :
    ImproperSpecialElementNeutralization (model raw 2).elements [7, 0, 8] ∧
      ¬ ImproperInvalidSpecialElementHandling (model raw 2) [7, 0, 8] := by
  refine ⟨unquoted_separator_changes_interpretation, ?_⟩
  rintro ⟨_, _, _, wire, _, changed, invalid⟩
  have produced : wire = raw [7, 0, 8] := changed.1
  subst wire
  exact (by decide : ¬ (2 < (parse (raw [7, 0, 8])).length)) invalid.2

theorem quoted_all_grammars_safe (input maximumRecords) :
    ¬ ImproperInvalidSpecialElementHandling (model quoted maximumRecords) input :=
  neutralizedFlow_excludes_improperInvalidSpecialElementHandling (quoted_excludes_special_elements input)

abbrev noUserControl := { model raw 1 with
  elements := { elements raw with externallyInfluenced := fun _ => False } }

theorem uncontrolled_not_user_input (input) : ¬ ImproperInvalidSpecialElementHandling noUserControl input := by
  rintro ⟨_, _, influenced, _⟩
  exact influenced

abbrev invalidOtherWire := { model raw 1 with
  invalidUse := fun _ wire _ => wire = [] }

theorem unrelated_invalidity_not_a_witness :
    ¬ ImproperInvalidSpecialElementHandling invalidOtherWire [7, 0, 8] := by
  rintro ⟨_, _, _, wire, _, changed, invalid⟩
  have produced : wire = raw [7, 0, 8] := changed.1
  have emptyWire : wire = [] := invalid
  rw [produced] at emptyWire
  cases emptyWire

abbrev invalidOtherOutcome := { model raw 1 with invalidUse := fun _ _ outcome => outcome = none }

theorem unrelated_outcome_not_a_witness :
    ¬ ImproperInvalidSpecialElementHandling invalidOtherOutcome [7, 0, 8] := by
  rintro ⟨_, _, _, wire, outcome, changed, invalid⟩
  have interpreted : outcome = some (parse wire) := changed.2.2.1
  have absent : outcome = none := invalid
  rw [interpreted] at absent
  cases absent

theorem empty_input_safe (maximumRecords) :
    ¬ ImproperInvalidSpecialElementHandling (model raw maximumRecords) [] := by
  apply neutralizedFlow_excludes_improperInvalidSpecialElementHandling
  rintro ⟨_, _, wire, _, produced, special, _⟩
  have emptyWire : wire = [] := produced
  subst wire
  change Symbol.separator ∈ ([] : List Symbol) at special
  cases special

abbrev notConstructed := { model raw 1 with
  elements := { elements raw with constructed := fun _ => False } }

theorem construction_not_required : ImproperInvalidSpecialElementHandling notConstructed [7, 0, 8] :=
  invalid_record_use

abbrev strictElements := { elements raw with
  flow := { (elements raw).flow with interpret := fun wire outcome =>
    outcome = if (parse wire).length = 1 then some (parse wire) else none } }

abbrev strictModel : SpecialElementValidity (List Nat) (List Symbol) (List (List Nat)) where
  elements := strictElements
  invalidUse := fun _ _ outcome => outcome = none

theorem parse_failure_is_an_outcome : ImproperInvalidSpecialElementHandling strictModel [7, 0, 8] := by
  refine ⟨trivial, trivial, trivial, raw [7, 0, 8], none, ?_, rfl⟩
  exact ⟨rfl, by decide, rfl, by decide⟩

end CWE.SpecialElementValidityExamples
