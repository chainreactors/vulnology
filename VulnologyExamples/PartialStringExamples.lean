import Vulnology.Mod.PartialStringRuntime

namespace CWE.PartialStringExamples

open PartialStringRuntime

def request (left right : Bytes) (scope : Scope := .whole) : Request :=
  ⟨187, some left, some right, some scope⟩
def program (operator : Operator) (reporting : Reporting := .actual) : Program :=
  ⟨.compare (some operator), reporting⟩
def event (left right : Bytes) (scope : Scope) (operator : Operator) (reporting : Reporting := .actual) : Event :=
  let l := entity scope left
  let r := entity scope right
  let checks := scan l r operator
  ⟨scope, l, r, operator, checks, checks.all Inspection.equal, report reporting l r checks⟩

abbrev differing := request [65, 66] [65, 67]
abbrev equalInput := request [65, 66] [65, 66]
abbrev firstOnly := program (.limit 1)
abbrev full := program .full
abbrev partialEvent := event [65, 66] [65, 67] .whole (.limit 1)

theorem compared_event_is_applied (program request event)
    (actual : evaluate program request = .compared event) :
    (model program request event actual).operation.Applied () event.operator event.result :=
  ⟨⟨trivial, trivial, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem omitted_position_is_partial (program request event)
    (actual : evaluate program request = .compared event) (factor : Factor)
    (required : (model program request event actual).required () factor)
    (missing : ¬ examined event.checks factor) (noMismatch : ¬ mismatch event.checks) :
    PartialStringComparisonWeakness (model program request event actual) () :=
  ⟨⟨event.operator, event.result, compared_event_is_applied program request event actual⟩,
    trivial, noMismatch, factor, required, missing⟩

theorem truncated_actual : evaluate firstOnly differing = .compared partialEvent := rfl

theorem truncated_match_is_187 :
    PartialStringComparisonWeakness (model firstOnly differing partialEvent truncated_actual) () := by
  apply omitted_position_is_partial firstOnly differing partialEvent truncated_actual (.left 1) <;> simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal]

theorem partial_even_when_result_coincidentally_correct :
    let e := event [65, 66] [65, 66] .whole (.limit 1)
    ∃ actual : evaluate firstOnly equalInput = .compared e,
      e.result = true ∧ e.left = e.right ∧ PartialStringComparisonWeakness (model firstOnly equalInput e actual) () := by
  refine ⟨rfl, by simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal], rfl, ?_⟩
  apply omitted_position_is_partial firstOnly equalInput _ rfl (.left 1) <;> simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal]

theorem all_bytes_without_end_can_still_be_partial :
    let r := request [65] [65]
    let e := event [65] [65] .whole (.limit 1)
    ∃ actual : evaluate firstOnly r = .compared e,
      e.checks = [⟨0, some 65, some 65⟩] ∧ PartialStringComparisonWeakness (model firstOnly r e actual) () := by
  refine ⟨rfl, by simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal, report], ?_⟩
  apply omitted_position_is_partial firstOnly _ _ rfl (.left 1) <;> simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal]

theorem whole_empty_zero_limit_is_partial :
    let r := request [] []
    let p := program (.limit 0)
    let e := event [] [] .whole (.limit 0)
    ∃ actual : evaluate p r = .compared e,
      e.checks = [] ∧ PartialStringComparisonWeakness (model p r e actual) () := by
  refine ⟨rfl, by simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal, report], ?_⟩
  apply omitted_position_is_partial _ _ _ rfl (.left 0) <;> simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal]

theorem complete_prefix_entity_is_not_partial :
    let r := request [65, 66] [65, 67] (.prefix 1)
    let e := event [65, 66] [65, 67] (.prefix 1) (.limit 1)
    ∃ actual : evaluate firstOnly r = .compared e,
      e.result = true ∧ ¬ PartialStringComparisonWeakness (model firstOnly r e actual) () := by
  refine ⟨rfl, by simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal, report], ?_⟩
  apply complete_or_decisive_excludes_partialStringComparison (Or.inr ?_)
  intro factor required
  cases factor <;> simp [model, event, entity, examined, scan, Operator.next] at required ⊢ <;> omega

theorem complete_empty_prefix_needs_no_checks :
    let r := request [65] [66] (.prefix 0)
    let p := program (.limit 0)
    let e := event [65] [66] (.prefix 0) (.limit 0)
    ∃ actual : evaluate p r = .compared e,
      e.checks = [] ∧ ¬ PartialStringComparisonWeakness (model p r e actual) () := by
  refine ⟨rfl, by simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal, report], ?_⟩
  apply complete_or_decisive_excludes_partialStringComparison (Or.inr ?_)
  intro factor required
  cases factor <;> simp [model, event, entity] at required

theorem real_early_mismatch_is_not_partial :
    let r := request [65, 66] [67, 66]
    let e := event [65, 66] [67, 66] .whole (.limit 1)
    ∃ actual : evaluate firstOnly r = .compared e,
      e.result = false ∧ e.checks.length = 1 ∧
      ¬ PartialStringComparisonWeakness (model firstOnly r e actual) () := by
  refine ⟨rfl, by simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal], by simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal, report], ?_⟩
  apply decisive_mismatch_excludes_187 _ _ _ rfl
  exact ⟨⟨0, some 65, some 67⟩, by simp [event, entity, scan], by decide⟩

theorem either_shorter_operand_can_be_missed :
    (∃ actual : evaluate firstOnly (request [65] [65, 66]) =
        .compared (event [65] [65, 66] .whole (.limit 1)),
      PartialStringComparisonWeakness (model firstOnly (request [65] [65, 66]) _ actual) ()) ∧
    (∃ actual : evaluate firstOnly (request [65, 66] [65]) =
        .compared (event [65, 66] [65] .whole (.limit 1)),
      PartialStringComparisonWeakness (model firstOnly (request [65, 66] [65]) _ actual) ()) := by
  constructor
  all_goals refine ⟨rfl, ?_⟩
  all_goals apply omitted_position_is_partial _ _ _ rfl (.left 1) <;> simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal]

theorem nul_byte_is_not_an_end_marker :
    let r := request [0, 65] [0, 66]
    let e := event [0, 65] [0, 66] .whole (.limit 1)
    ∃ actual : evaluate firstOnly r = .compared e,
      PartialStringComparisonWeakness (model firstOnly r e actual) () := by
  refine ⟨rfl, ?_⟩
  apply omitted_position_is_partial _ _ _ rfl (.left 1) <;> simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal]

theorem forged_reports_do_not_complete_actual_checks :
    let p := program (.limit 1) .forgeFull
    let e := event [65, 66] [65, 67] .whole (.limit 1) .forgeFull
    ∃ actual : evaluate p differing = .compared e,
      e.reported ≠ e.checks ∧ PartialStringComparisonWeakness (model p differing e actual) () := by
  refine ⟨rfl, by simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal, report], ?_⟩
  apply omitted_position_is_partial _ _ _ rfl (.left 1) <;> simp [model, event, entity, examined, mismatch, scan, Operator.next, Inspection.equal]

theorem constant_with_full_report_is_not_a_comparison (event : Event) :
    evaluate ⟨.constant true, .forgeFull⟩ differing ≠ .compared event := by
  simp [evaluate, differing, request, validBytes, validScope, Scope.fits]

theorem known_bad_inputs_are_distinct :
    evaluate full (request [256] []) = .error .invalidLeft ∧
    evaluate full (request [] [256]) = .error .invalidRight ∧
    evaluate (program (.limit 66)) differing = .error .invalidOperator ∧
    evaluate ⟨.compare none, .actual⟩ differing = .error .unknownOperator ∧
    evaluate full (request [] [65] (.prefix 1)) = .error .shortLeftPrefix ∧
    evaluate full (request [65] [] (.prefix 1)) = .error .shortRightPrefix := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem erased_report_does_not_erase_full_comparison (request event)
    (actual : evaluate (program .full .erase) request = .compared event) :
    event.reported = [] ∧ ¬ PartialStringComparisonWeakness (model (program .full .erase) request event actual) () := by
  constructor
  · simpa [program, report] using (event_shape actual).2.2.2
  · exact full_comparison_excludes_187 _ _ _ actual

end CWE.PartialStringExamples
