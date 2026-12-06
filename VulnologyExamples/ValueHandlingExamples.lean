import Vulnology.CWE.HandlingObservation
import Vulnology.CWE.OccurrenceBounds
import Vulnology.CWE.ParameterValues
import Vulnology.CWE.CWE232UndefinedValues

/-! Executable named-value protocol. The approved intent permits rejection or
one supported value at the declared value role. The unchecked handler accepts and
collects every data value; the repaired handler checks shape, role and support.
This AST boundary makes no claim about an external language parser. -/
namespace CWE.ValueHandlingExamples

abbrev Input := ParameterValues Nat

def singleValue : OccurrenceBounds where
  minimum := fun slot => if slot = 0 then 1 else 0
  maximum := fun slot => if slot = 0 then 1 else 0
  coherent := fun _ => Nat.le_refl _

def dataValues (input : Input) : List Nat :=
  input.values.filterMap fun value => match value.presence with
    | .data data => some data
    | _ => none

def Expected (input : Input) (meaning : List Nat) : Prop :=
  input.parameter.slot = 7 ∧ ∃ position data,
    input.values = [⟨⟨0, position⟩, .data data⟩] ∧ data ≤ 9 ∧ meaning = [data]

def repaired (input : Input) : Option (List Nat) :=
  match input.values with
  | [⟨⟨slot, _⟩, .data data⟩] =>
    if input.parameter.slot = 7 ∧ slot = 0 ∧ data ≤ 9 then some [data] else none
  | _ => none

def model (handle : Input → Option (List Nat)) : ValueHandling Input Input (List Nat) Nat where
  observed := {
    flow := {
      inScope := fun _ => True
      produced := fun input wire => wire = input
      interpret := fun wire outcome => outcome = handle wire
      acceptable := Expected }
    received := fun _ => True
    intended := fun input outcome => outcome = none ∨ ∃ meaning, outcome = some meaning ∧ Expected input meaning
    observes := fun _ wire _ groups => groups = [wire] }
  nameDefined := fun _ name => name = 7
  rule := fun _ _ => singleValue
  supported := fun _ _ data => data ≤ 9

def unchecked := model (fun input => some (dataValues input))

def present (data position : Nat) : ObservedValue Nat := ⟨⟨0, position⟩, .data data⟩
def group (values : List (ObservedValue Nat)) : Input := ⟨⟨7, 0⟩, values⟩
def absent : Input := group []
def empty : Input := group [⟨⟨0, 1⟩, .empty⟩]
def blank : Input := group [⟨⟨0, 1⟩, .blank⟩]
def nullValue : Input := group [⟨⟨0, 1⟩, .null⟩]
def extra : Input := group [present 4 1, present 5 2]
def unsupported : Input := group [present 42 1]
def valid : Input := group [present 4 1]
def repeatedEvidence : Input := group [present 4 1, present 4 1]
def unknownName : Input := ⟨⟨8, 0⟩, [present 42 1]⟩

theorem failure_of_defect {input : Input} {defect : Input → List (ParameterValues Nat) → Prop}
    (bad : defect input [input]) (changed : ¬ Expected input (dataValues input)) :
    unchecked.observed.Failure defect input := by
  refine ⟨trivial, trivial, input, some (dataValues input), [input], rfl, rfl, rfl, bad, ?_⟩
  rintro (impossible | ⟨meaning, same, expected⟩)
  · cases impossible
  · cases same
    exact changed expected

theorem absent_value : ImproperMissingValueHandling unchecked absent := by
  apply failure_of_defect
  · exact ⟨absent, by simp, rfl, 0, by decide⟩
  · rintro ⟨_, position, data, same, _⟩
    cases same

theorem empty_value : ImproperMissingValueHandling unchecked empty := by
  apply failure_of_defect
  · exact ⟨empty, by simp, rfl, 0, by decide⟩
  · rintro ⟨_, position, data, same, _⟩
    cases same

theorem blank_value : ImproperMissingValueHandling unchecked blank := by
  apply failure_of_defect
  · exact ⟨blank, by simp, rfl, 0, by decide⟩
  · rintro ⟨_, position, data, same, _⟩
    cases same

theorem null_value : ImproperMissingValueHandling unchecked nullValue := by
  apply failure_of_defect
  · exact ⟨nullValue, by simp, rfl, 0, by decide⟩
  · rintro ⟨_, position, data, same, _⟩
    cases same

theorem extra_values : ImproperExtraValueHandling unchecked extra := by
  apply failure_of_defect
  · exact ⟨extra, by simp, rfl, Or.inr ⟨0, by decide, by decide⟩⟩
  · rintro ⟨_, position, data, same, _⟩
    cases same

theorem unsupported_value : ImproperUndefinedValueHandling unchecked unsupported := by
  apply failure_of_defect
  · exact ⟨unsupported, by simp, rfl, present 42 1, by simp [unsupported, group], 42, rfl, by change ¬ 42 ≤ 9; decide⟩
  · rintro ⟨_, position, data, same, supported, _⟩
    have : data = 42 := by simpa [unsupported, group, present] using (congrArg (fun xs => xs.head?.map ObservedValue.presence) same).symm
    subst data
    exact (by decide : ¬ 42 ≤ 9) supported

theorem valid_safe : ¬ ImproperValueHandling unchecked valid := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact Or.inr ⟨[4], rfl, rfl, 1, 4, rfl, by decide, rfl⟩

theorem repeated_position_not_extra : ¬ unchecked.Extra repeatedEvidence [repeatedEvidence] := by
  rintro ⟨p, member, _, forbidden | ⟨slot, permitted, extraCount⟩⟩
  · simp only [List.mem_singleton] at member
    subst p
    rcases forbidden with ⟨value, member, impossible⟩
    simp [ParameterValues.occurrences, repeatedEvidence, group, present] at member
    subst value
    simp [unchecked, model, singleValue, OccurrenceBounds.occurrenceRule] at impossible
  · simp only [List.mem_singleton] at member
    subst p
    have zero : slot = 0 := by
      by_cases same : slot = 0
      · exact same
      · simp [unchecked, model, singleValue, OccurrenceBounds.occurrenceRule, same] at permitted
    subst slot
    exact (by decide : ¬ 1 < 1) extraCount

def optional : ValueHandling Input Input (List Nat) Nat :=
  { unchecked with rule := fun _ _ => { singleValue with minimum := fun _ => 0, coherent := fun _ => Nat.zero_le _ } }

def repeatedExtra : Input := group [present 4 1, present 4 1, present 5 2]

theorem duplicate_evidence_does_not_hide_extra : ImproperExtraValueHandling unchecked repeatedExtra := by
  apply failure_of_defect
  · exact ⟨repeatedExtra, by simp, rfl, Or.inr ⟨0, by decide, by decide⟩⟩
  · rintro ⟨_, position, data, same, _⟩
    cases same

theorem optional_value_not_missing : ¬ optional.Missing absent [absent] := by
  rintro ⟨_, _, _, slot, impossible⟩
  exact Nat.not_lt_zero (SyntaxOccurrence.count _ slot) impossible

theorem missing_name_not_missing_value (input : Input) : ¬ unchecked.Missing input [] := by
  rintro ⟨_, impossible, _⟩
  cases impossible

theorem unknown_name_not_unsupported_value : ¬ unchecked.Undefined unknownName [unknownName] := by
  rintro ⟨p, member, defined, _⟩
  simp only [List.mem_singleton] at member
  subst p
  cases defined

def unobserved : ValueHandling Input Input (List Nat) Nat :=
  { unchecked with observed := { unchecked.observed with observes := fun _ _ _ _ => False } }

theorem no_observation : ¬ ImproperValueHandling unobserved absent := by
  rintro ⟨_, _, _, _, _, _, _, impossible, _⟩
  cases impossible

theorem rejected_safe (input : Input) : ¬ ImproperValueHandling (model (fun _ => none)) input := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome _ interpreted
  exact Or.inl interpreted

theorem repaired_correct (input : Input) :
    (model repaired).observed.intended input (repaired input) := by
  unfold repaired
  split
  next slot position data shape =>
    split
    next good =>
      exact Or.inr ⟨[data], rfl, good.1, position, data, good.2.1 ▸ shape, good.2.2, rfl⟩
    next => exact Or.inl rfl
  next => exact Or.inl rfl

theorem repaired_all_safe (input : Input) : ¬ ImproperValueHandling (model repaired) input := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact repaired_correct input

def twoRequired : ValueHandling Input Input (List Nat) Nat :=
  { unchecked with
    rule := fun _ _ => {
      minimum := fun slot => if slot = 0 then 2 else 0
      maximum := fun slot => if slot = 0 then 2 else 0
      coherent := fun _ => Nat.le_refl _ }
    observed := { unchecked.observed with intended := fun _ outcome =>
      outcome = none ∨ ∃ meaning, outcome = some meaning ∧ meaning.length = 2 } }

theorem two_required_one_supplied : ImproperMissingValueHandling twoRequired valid := by
  refine ⟨trivial, trivial, valid, some [4], [valid], rfl, rfl, rfl,
    ⟨valid, by simp, rfl, 0, by decide⟩, ?_⟩
  rintro (impossible | ⟨meaning, same, length⟩)
  · cases impossible
  · cases same
    cases length

theorem two_values_allowed : ¬ ImproperValueHandling twoRequired extra := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact Or.inr ⟨[4, 5], rfl, rfl⟩

theorem duplicate_not_second_value : twoRequired.Missing repeatedEvidence [repeatedEvidence] :=
  ⟨repeatedEvidence, by simp, rfl, 0, by decide⟩

end CWE.ValueHandlingExamples
