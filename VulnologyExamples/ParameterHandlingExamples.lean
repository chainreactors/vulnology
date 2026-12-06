import Vulnology.Mod.ParameterHandling
import Vulnology.CWE.ParameterValues

/-! The same parameter/value AST supports an independent name-handling model.
Values are intentionally unconstrained here: a correct name with missing or
extra values is not, by that fact alone, a parameter-name handling weakness. -/
namespace CWE.ParameterHandlingExamples

abbrev Input := List (ParameterValues Nat)

def parameters (input : Input) : List SyntaxOccurrence := input.map ParameterValues.parameter

def oneName : OccurrenceBounds where
  minimum := fun slot => if slot = 7 then 1 else 0
  maximum := fun slot => if slot = 7 then 1 else 0
  coherent := fun _ => Nat.le_refl _

def names (input : Input) : List Nat := (parameters input).map SyntaxOccurrence.slot

def Expected (input : Input) (meaning : List Nat) : Prop :=
  meaning = [7] ∧ ∃ position, parameters input = [⟨7, position⟩]

def repaired (input : Input) : Option (List Nat) :=
  match input with
  | [group] => if group.parameter.slot = 7 then some [7] else none
  | _ => none

def model (handle : Input → Option (List Nat)) : ParameterHandling Input Input (List Nat) where
  observed := {
    flow := {
      inScope := fun _ => True
      produced := fun input wire => wire = input
      interpret := fun wire outcome => outcome = handle wire
      acceptable := Expected }
    received := fun _ => True
    intended := fun input outcome => outcome = none ∨ ∃ meaning, outcome = some meaning ∧ Expected input meaning
    observes := fun _ wire _ found => found = parameters wire }
  rule := fun _ => oneName

def unchecked := model (fun input => some (names input))

def group (name position : Nat) (values : List (ObservedValue Nat)) : ParameterValues Nat :=
  ⟨⟨name, position⟩, values⟩

def valid : Input := [group 7 0 [⟨⟨0, 1⟩, .data 4⟩]]
def extra : Input := [group 7 0 [], group 7 2 []]
def unknown : Input := [group 8 0 [⟨⟨0, 1⟩, .data 4⟩]]
def missingValue : Input := [group 7 0 []]
def extraValues : Input := [group 7 0 [⟨⟨0, 1⟩, .data 4⟩, ⟨⟨0, 2⟩, .data 5⟩]]
def repeatedEvidence : Input := [group 7 0 [], group 7 0 []]

theorem failure_of_defect {input : Input} {defect : Input → List SyntaxOccurrence → Prop}
    (bad : defect input (parameters input)) (changed : ¬ Expected input (names input)) :
    unchecked.observed.Failure defect input := by
  refine ⟨trivial, trivial, input, some (names input), parameters input, rfl, rfl, rfl, bad, ?_⟩
  rintro (impossible | ⟨meaning, same, expected⟩)
  · cases impossible
  · cases same
    exact changed expected

theorem missing_name : ImproperParameterHandling unchecked [] := by
  apply failure_of_defect
  · exact Or.inl ⟨7, by decide⟩
  · rintro ⟨impossible, _⟩
    cases impossible

theorem extra_names : ImproperExtraParameterHandling unchecked extra := by
  apply failure_of_defect
  · exact ⟨7, by decide, by decide⟩
  · rintro ⟨impossible, _⟩
    cases impossible

theorem unsupported_name : ImproperUndefinedParameterHandling unchecked unknown := by
  apply failure_of_defect
  · exact ⟨⟨8, 0⟩, by simp [parameters, unknown, group], rfl⟩
  · rintro ⟨impossible, _⟩
    cases impossible

theorem supported_name_safe (values : List (ObservedValue Nat)) (position : Nat) :
    ¬ ImproperParameterHandling unchecked [group 7 position values] := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact Or.inr ⟨[7], rfl, rfl, position, rfl⟩

theorem missing_value_not_parameter_failure : ¬ ImproperParameterHandling unchecked missingValue :=
  supported_name_safe [] 0

theorem extra_values_not_parameter_failure : ¬ ImproperParameterHandling unchecked extraValues :=
  supported_name_safe _ 0

theorem repeated_position_not_extra : ¬ unchecked.Extra repeatedEvidence (parameters repeatedEvidence) := by
  rintro ⟨slot, permitted, extraCount⟩
  have same : slot = 7 := by
    by_cases same : slot = 7
    · exact same
    · simp [unchecked, model, oneName, OccurrenceBounds.occurrenceRule, same] at permitted
  subst slot
  exact (by decide : ¬ 1 < 1) extraCount

theorem unknown_not_extra : ¬ unchecked.Extra unknown (parameters unknown) := by
  rintro ⟨slot, permitted, extraCount⟩
  have same : slot = 7 := by
    by_cases same : slot = 7
    · exact same
    · simp [unchecked, model, oneName, OccurrenceBounds.occurrenceRule, same] at permitted
  subst slot
  exact (by decide : ¬ 1 < 0) extraCount

def unobserved : ParameterHandling Input Input (List Nat) :=
  { unchecked with observed := { unchecked.observed with observes := fun _ _ _ _ => False } }

theorem no_observation : ¬ ImproperParameterHandling unobserved [] := by
  rintro ⟨_, _, _, _, _, _, _, impossible, _⟩
  cases impossible

theorem rejected_safe (input : Input) : ¬ ImproperParameterHandling (model (fun _ => none)) input := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome _ interpreted
  exact Or.inl interpreted

theorem repaired_correct (input : Input) : (model repaired).observed.intended input (repaired input) := by
  cases input with
  | nil => exact Or.inl rfl
  | cons p rest =>
    cases rest with
    | nil =>
      dsimp only [repaired]
      split
      next name =>
        refine Or.inr ⟨[7], rfl, rfl, p.parameter.position, ?_⟩
        change [p.parameter] = [⟨7, p.parameter.position⟩]
        exact congrArg List.singleton (congrArg (fun slot => SyntaxOccurrence.mk slot p.parameter.position) name)
      next => exact Or.inl rfl
    | cons _ _ => exact Or.inl rfl

theorem repaired_all_safe (input : Input) : ¬ ImproperParameterHandling (model repaired) input := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact repaired_correct input

def repeatedExtra : Input := [group 7 0 [], group 7 0 [], group 7 2 []]

theorem duplicate_evidence_does_not_hide_extra : ImproperExtraParameterHandling unchecked repeatedExtra := by
  apply failure_of_defect
  · exact ⟨7, by decide, by decide⟩
  · rintro ⟨impossible, _⟩
    cases impossible

def distinctNames : Input := [group 7 0 [], group 8 2 []]

def twoNames : ParameterHandling Input Input (List Nat) :=
  { unchecked with rule := fun _ => {
    minimum := fun _ => 0
    maximum := fun slot => if slot = 7 ∨ slot = 8 then 1 else 0
    coherent := fun _ => Nat.zero_le _ } }

theorem distinct_names_not_extra : ¬ twoNames.Extra distinctNames (parameters distinctNames) := by
  rintro ⟨slot, permitted, extraCount⟩
  by_cases seven : slot = 7
  · subst slot
    exact (by decide : ¬ 1 < 1) extraCount
  · by_cases eight : slot = 8
    · subst slot
      exact (by decide : ¬ 1 < 1) extraCount
    · simp [twoNames, OccurrenceBounds.occurrenceRule, seven, eight] at permitted

end CWE.ParameterHandlingExamples
