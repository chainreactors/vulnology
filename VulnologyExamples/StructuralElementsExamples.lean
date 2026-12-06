import Vulnology.Mod.ElementCompleteness
import Vulnology.CWE.ElementProtocol

/-! An executable element protocol. Required component counts can vary by
element; physical positions are counted once. Approved processing permits
rejection or preserves values of completely specified elements. -/
namespace CWE.StructuralElementsExamples

open ElementProtocol

def Complete (input : Input) : Prop :=
  ∀ element ∈ input, element.expected ≤ SyntaxOccurrence.count element.components 1


def repaired (input : Input) : Option (List Nat) :=
  if input.all (fun element => decide (element.expected ≤ SyntaxOccurrence.count element.components 1)) then
    some (values input)
  else none

def observation (handle : Input → Option (List Nat)) : HandlingObservation Input Input (List Nat) (List Element) where
  flow := {
    inScope := fun _ => True
    produced := fun input wire => wire = input
    interpret := fun wire outcome => outcome = handle wire
    acceptable := fun input meaning => Complete input ∧ meaning = values input }
  received := fun _ => True
  intended := fun input outcome => outcome = none ∨ (outcome = some (values input) ∧ Complete input)
  observes := fun _ wire _ elements => elements = wire

def structures (handle : Input → Option (List Nat)) : StructuralHandling Input Input (List Nat) Element where
  observed := observation handle
  related := fun _ elements => ∃ element ∈ elements, element.structural = true

def completeness (handle : Input → Option (List Nat)) : ElementCompleteness Input Input (List Nat) Element where
  observed := observation handle
  components := fun _ => Element.components
  required := fun _ element => {
    minimum := fun slot => if slot = 1 then element.expected else 0
    maximum := fun slot => if slot = 1 then element.expected else 0
    coherent := fun _ => Nat.le_refl _ }

def structuralCompleteness (handle : Input → Option (List Nat)) :
    StructuralElementCompleteness Input Input (List Nat) Element where
  elements := completeness handle
  structural := fun _ element => element.structural = true

def raw (input : Input) : Option (List Nat) := some (values input)

def incomplete : Input := [⟨0, true, [], 1, 7⟩]
def atomicIncomplete : Input := [⟨0, false, [], 1, 7⟩]
def complete : Input := [⟨0, true, [⟨1, 1⟩], 1, 7⟩]
def partiallySpecified : Input := [⟨0, true, [⟨1, 1⟩], 2, 7⟩]
def repeatedParts : Input := [⟨0, true, [⟨1, 1⟩, ⟨1, 1⟩], 2, 7⟩]
def optional : Input := [⟨0, true, [], 0, 7⟩]

theorem raw_failure {input : Input} {defect : Input → List Element → Prop}
    (bad : defect input input) (missing : ¬ Complete input) :
    (observation raw).Failure defect input := by
  refine ⟨trivial, trivial, input, raw input, input, rfl, rfl, rfl, bad, ?_⟩
  rintro (impossible | ⟨_, specified⟩)
  · cases impossible
  · exact missing specified

theorem incomplete_structural : ImproperIncompleteStructuralElementHandling (structuralCompleteness raw) incomplete := by
  apply raw_failure
  · exact ⟨⟨0, true, [], 1, 7⟩, by simp [incomplete], rfl, 1, by decide⟩
  · intro all
    exact (by decide : ¬ 1 ≤ 0) (all ⟨0, true, [], 1, 7⟩ (by simp [incomplete]))

theorem incomplete_atomic : FailureToHandleIncompleteElement (completeness raw) atomicIncomplete := by
  apply raw_failure
  · exact ⟨⟨0, false, [], 1, 7⟩, by simp [atomicIncomplete], 1, by decide⟩
  · intro all
    exact (by decide : ¬ 1 ≤ 0) (all ⟨0, false, [], 1, 7⟩ (by simp [atomicIncomplete]))

theorem atomic_not_structural :
    ¬ ImproperIncompleteStructuralElementHandling (structuralCompleteness raw) atomicIncomplete := by
  rintro ⟨_, _, _, _, elements, produced, _, observed, ⟨element, member, structural, _⟩, _⟩
  subst elements
  subst_vars
  simp [atomicIncomplete] at member
  subst element
  cases structural

theorem atomic_not_complex : ¬ ImproperStructuralElementHandling (structures raw) atomicIncomplete := by
  rintro ⟨_, _, wire, _, elements, produced, _, observed, ⟨element, member, structural⟩, _⟩
  subst elements
  subst wire
  simp [atomicIncomplete] at member
  subst element
  cases structural

theorem partial_specification : ImproperIncompleteStructuralElementHandling (structuralCompleteness raw) partiallySpecified := by
  apply raw_failure
  · exact ⟨⟨0, true, [⟨1, 1⟩], 2, 7⟩, by simp [partiallySpecified], rfl, 1, by decide⟩
  · intro all
    exact (by decide : ¬ 2 ≤ 1) (all ⟨0, true, [⟨1, 1⟩], 2, 7⟩ (by simp [partiallySpecified]))

theorem duplicate_not_second_component :
    ImproperIncompleteStructuralElementHandling (structuralCompleteness raw) repeatedParts := by
  apply raw_failure
  · exact ⟨⟨0, true, [⟨1, 1⟩, ⟨1, 1⟩], 2, 7⟩, by simp [repeatedParts], rfl, 1, by decide⟩
  · intro all
    exact (by decide : ¬ 2 ≤ 1) (all ⟨0, true, [⟨1, 1⟩, ⟨1, 1⟩], 2, 7⟩ (by simp [repeatedParts]))

theorem optional_safe : ¬ FailureToHandleIncompleteElement (completeness raw) optional := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  refine Or.inr ⟨rfl, ?_⟩
  intro element member
  simp [optional] at member
  subst element
  exact Nat.zero_le _

theorem no_element_not_incomplete : ¬ FailureToHandleIncompleteElement (completeness raw) [] := by
  rintro ⟨_, _, wire, _, elements, produced, _, observed, ⟨_, member, _⟩, _⟩
  subst elements
  subst wire
  cases member

theorem complete_safe : ¬ ImproperStructuralElementHandling (structures raw) complete := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  refine Or.inr ⟨rfl, ?_⟩
  intro element member
  simp [complete] at member
  subst element
  decide

def broken (_ : Input) : Option (List Nat) := some []

theorem valid_structure_bad_processing : ImproperStructuralElementHandling (structures broken) complete := by
  refine ⟨trivial, trivial, complete, some [], complete, rfl, rfl, rfl,
    ⟨⟨0, true, [⟨1, 1⟩], 1, 7⟩, by simp [complete], rfl⟩, ?_⟩
  rintro (impossible | ⟨impossible, _⟩)
  · cases impossible
  · cases impossible

theorem valid_structure_not_228 :
    ¬ ImproperSyntacticStructureHandling ((structures broken).syntaxHandling (fun _ wire => Complete wire)) complete := by
  rintro ⟨_, _, wire, _, produced, _, invalid, _⟩
  subst wire
  apply invalid
  intro element member
  simp [complete] at member
  subst element
  decide

def unobserved : StructuralHandling Input Input (List Nat) Element :=
  { structures broken with observed := { observation broken with observes := fun _ _ _ _ => False } }

theorem no_observation : ¬ ImproperStructuralElementHandling unobserved complete := by
  rintro ⟨_, _, _, _, _, _, _, impossible, _⟩
  cases impossible

theorem repaired_correct (input : Input) : (observation repaired).intended input (repaired input) := by
  unfold repaired
  split
  next all =>
    refine Or.inr ⟨rfl, ?_⟩
    simpa only [List.all_eq_true, decide_eq_true_eq] using all
  next => exact Or.inl rfl

theorem repaired_structures_safe (input : Input) : ¬ ImproperStructuralElementHandling (structures repaired) input := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact repaired_correct input

theorem repaired_elements_safe (input : Input) : ¬ FailureToHandleIncompleteElement (completeness repaired) input := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact repaired_correct input

theorem repaired_structural_completeness_safe (input : Input) :
    ¬ ImproperIncompleteStructuralElementHandling (structuralCompleteness repaired) input := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact repaired_correct input

theorem complete_processing_error_not_incompleteness :
    ¬ FailureToHandleIncompleteElement (completeness broken) complete := by
  rintro ⟨_, _, wire, _, elements, produced, _, observed, ⟨element, member, slot, missing⟩, _⟩
  subst elements
  subst wire
  simp [complete] at member
  subst element
  by_cases one : slot = 1
  · subst slot
    exact (by decide : ¬ 1 < 1) missing
  · simp [completeness, one] at missing

theorem incomplete_in_complex_context : ImproperStructuralElementHandling (structures raw) incomplete := by
  apply incompleteElementHandling_with_complex_context_implies_improperStructuralElementHandling
    (related := (structures raw).related)
    (incompleteStructuralElementHandling_implies_failureToHandleIncompleteElement incomplete_structural)
  intro wire outcome elements produced _ observed _
  subst elements
  subst wire
  exact ⟨⟨0, true, [], 1, 7⟩, by simp [incomplete], rfl⟩

theorem incomplete_with_invalidity_binding :
    ImproperSyntacticStructureHandling ((structures raw).syntaxHandling (fun _ wire => Complete wire)) incomplete := by
  apply structuralElementHandling_with_invalidity_binding_implies_improperSyntacticStructureHandling incomplete_in_complex_context
  intro wire outcome elements produced _ _ _ specified
  subst wire
  exact (by decide : ¬ 1 ≤ 0) (specified ⟨0, true, [], 1, 7⟩ (by simp [incomplete]))

end CWE.StructuralElementsExamples
