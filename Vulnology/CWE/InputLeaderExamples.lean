import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.CWE148InputLeaders

/-! An executable header protocol. The multi-code-unit leader is [1, 2];
leading 1/2 units are header material, and the first other unit starts literal
body data. Missing headers select an unframed interpretation; malformed headers
fail parsing; repeated complete headers select an alternate interpretation.
Canonical repair replaces the complete header region with one valid leader. -/
namespace CWE.InputLeaderExamples

def headerUnit (value : Nat) : Bool := value == 1 || value == 2

def body (input : List Nat) : List Nat := input.dropWhile headerUnit

def fragments : List Nat → List (List Nat)
  | [] => []
  | 1 :: 2 :: rest => [1, 2] :: fragments rest
  | value :: rest => [value] :: fragments rest

def observe (wire : List Nat) : LeaderObservation Nat :=
  ⟨fragments (wire.takeWhile headerUnit)⟩

inductive Meaning where
  | message (data : List Nat)
  | unframed (data : List Nat)
  | alternate (data : List Nat)
  deriving DecidableEq

def parse (wire : List Nat) : Option Meaning :=
  if (observe wire).leaders = [] then some (.unframed (body wire))
  else if (observe wire).leaders = [[1, 2]] then some (.message (body wire))
  else if ((observe wire).leaders.all fun leader => leader == [1, 2]) then
    some (.alternate (body wire))
  else none

def raw (input : List Nat) := input
def repair (input : List Nat) := [1, 2] ++ body input

abbrev rule (required single : Bool) : LeaderRule Nat where
  marker := [1, 2]
  nonempty := by decide
  required := required
  single := single

abbrev elements (render : List Nat → List Nat) : SpecialElementFlow (List Nat) (List Nat) Meaning where
  flow := {
    inScope := fun _ => True
    produced := fun input wire => wire = render input
    interpret := fun wire outcome => outcome = parse wire
    acceptable := fun input meaning => meaning = .message (body input) }
  received := fun _ => True
  externallyInfluenced := fun _ => True
  constructed := fun _ => True
  special := fun _ wire => (observe wire).leaders ≠ [[1, 2]]
  intended := fun input outcome => outcome = some (.message (body input))

def model (render : List Nat → List Nat) (required single : Bool := true) :
    InputLeaders (List Nat) (List Nat) Meaning Nat where
  observed := {
    elements := elements render
    observes := fun input wire outcome observation => wire = render input ∧
      outcome = parse wire ∧ observation = observe wire }
  rule := fun _ => rule required single

theorem body_has_no_header (input : List Nat) : (body input).takeWhile headerUnit = [] := by
  induction input with
  | nil => rfl
  | cons value rest ih =>
    by_cases leading : headerUnit value = true
    · simpa [body, List.dropWhile_cons, leading] using ih
    · simp [body, List.dropWhile_cons, leading]

theorem body_idempotent (input : List Nat) : body (body input) = body input := by
  induction input with
  | nil => rfl
  | cons value rest ih =>
    by_cases leading : headerUnit value = true
    · simpa [body, List.dropWhile_cons, leading] using ih
    · simp [body, List.dropWhile_cons, leading]

theorem repaired_observation (input : List Nat) : (observe (repair input)).leaders = [[1, 2]] := by
  simp [observe, repair, headerUnit, body_has_no_header, fragments]

theorem repaired_body (input : List Nat) : body (repair input) = body input := by
  simpa [body, repair, headerUnit] using body_idempotent input

theorem repair_preserves_body (input : List Nat) : parse (repair input) = some (.message (body input)) := by
  simp [parse, repaired_observation, repaired_body]

theorem repaired_excludes_special_elements (input : List Nat) :
    ¬ ImproperSpecialElementNeutralization (elements repair) input := by
  rintro ⟨_, _, wire, outcome, produced, _, interpreted, changed⟩
  subst wire
  subst outcome
  exact changed (repair_preserves_body input)

theorem repaired_all_rules_safe (input required single) :
    ¬ ImproperInputLeaderNeutralization (model repair required single) input :=
  neutralizedFlow_excludes_observedSpecialElementsFailure (repaired_excludes_special_elements input)

theorem exposes {input required single} (issue : LeaderIssue)
    (defect : (rule required single).Defect issue (observe (raw input)))
    (special : (observe (raw input)).leaders ≠ [[1, 2]])
    (changed : parse (raw input) ≠ some (.message (body input))) :
    ImproperInputLeaderNeutralization (model raw required single) input :=
  ⟨trivial, trivial, raw input, parse (raw input), observe (raw input),
    ⟨rfl, special, rfl, changed⟩, ⟨rfl, rfl, rfl⟩, issue, defect⟩

theorem missing_leader : ImproperInputLeaderNeutralization (model raw) [7, 8] := by
  apply exposes .missing
  · exact ⟨rfl, rfl⟩
  · decide
  · decide

theorem empty_input_missing_leader : ImproperInputLeaderNeutralization (model raw) [] := by
  apply exposes .missing
  · exact ⟨rfl, rfl⟩
  · decide
  · decide

theorem malformed_leader : ImproperInputLeaderNeutralization (model raw) [1, 7, 8] := by
  apply exposes .malformed
  · exact ⟨[1], by decide, by decide⟩
  · decide
  · decide

theorem multiple_leaders : ImproperInputLeaderNeutralization (model raw) [1, 2, 1, 2, 7] := by
  apply exposes .multiple
  · exact ⟨rfl, by decide⟩
  · decide
  · decide

theorem malformed_result_is_none : parse [1, 7, 8] = none := rfl

theorem valid_leader_safe : ¬ ImproperInputLeaderNeutralization (model raw) [1, 2, 7, 1, 2] := by
  apply neutralizedFlow_excludes_observedSpecialElementsFailure
  rintro ⟨_, _, wire, _, produced, special, _⟩
  have producedWire : wire = [1, 2, 7, 1, 2] := produced
  subst wire
  exact special rfl

theorem optional_missing_not_a_defect : ¬ ImproperInputLeaderNeutralization (model raw false true) [7, 8] := by
  rintro ⟨_, _, wire, _, observation, changed, binding, issue, defect⟩
  have observed : observation = observe wire := binding.2.2
  have produced : wire = [7, 8] := changed.1
  subst wire
  subst observation
  cases issue <;> simp [model, InputLeaders.Defect, rule, LeaderRule.Defect, observe,
    raw, fragments, headerUnit] at defect

theorem permitted_multiple_not_a_defect :
    ¬ ImproperInputLeaderNeutralization (model raw true false) [1, 2, 1, 2, 7] := by
  rintro ⟨_, _, wire, _, observation, changed, binding, issue, defect⟩
  have observed : observation = observe wire := binding.2.2
  have produced : wire = [1, 2, 1, 2, 7] := changed.1
  subst wire
  subst observation
  cases issue <;> simp [model, InputLeaders.Defect, rule, LeaderRule.Defect, observe,
    raw, fragments, headerUnit] at defect

abbrev missingObservation := { model raw with observed := {
  elements := elements raw
  observes := fun _ _ _ _ => False } }

theorem missing_observation_safe (input) : ¬ ImproperInputLeaderNeutralization missingObservation input := by
  rintro ⟨_, _, _, _, _, _, observed, _⟩
  exact observed

abbrev observationOnOtherWire := { model raw with observed := {
  elements := elements raw
  observes := fun _ wire _ observation => wire = [1, 2, 7] ∧ observation = observe wire } }

theorem other_wire_not_a_binding : ¬ ImproperInputLeaderNeutralization observationOnOtherWire [7, 8] := by
  rintro ⟨_, _, wire, _, _, changed, observed, _⟩
  have produced : wire = [7, 8] := changed.1
  have otherWire : wire = [1, 2, 7] := observed.1
  rw [produced] at otherWire
  cases otherWire

abbrev observationOnOtherOutcome := { model raw with observed := {
  elements := elements raw
  observes := fun _ _ outcome observation => outcome = none ∧ observation = observe [] } }

theorem other_outcome_not_a_binding : ¬ ImproperInputLeaderNeutralization observationOnOtherOutcome [7, 8] := by
  rintro ⟨_, _, wire, outcome, _, changed, observed, _⟩
  have produced : wire = [7, 8] := changed.1
  have interpreted : outcome = parse wire := changed.2.2.1
  have absent : outcome = none := observed.1
  subst wire
  rw [interpreted] at absent
  cases absent

end CWE.InputLeaderExamples
