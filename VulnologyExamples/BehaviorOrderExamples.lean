import Vulnology.CWE.BehaviorOrderProperties

namespace CWE.BehaviorOrderExamples

open BehaviorOrderRuntime

def faithful : Program := ⟨.approved, .actual⟩
def reversed : Program := ⟨.reversed, .actual⟩
def forged : Program := ⟨.reversed, .forgeApproved⟩
def empty : Program := ⟨.noop, .actual⟩
def request : Request := ⟨17, some .inspectFirst, some true, some 4⟩
def rejected : Request := { request with input := some false }

theorem reversed_has_actual_related_actions :
    (evaluate reversed request).state =
      ⟨some 5, [.incremented 4 5, .inspected true], none⟩ := rfl

theorem reversed_is_696 : IncorrectBehaviorOrder (model reversed) := by
  refine ⟨request, 0, 1, .effect, .inspect, rfl, trivial, by decide, ?_, ?_, ?_, ?_⟩
  · exact ⟨.incremented 4 5, by decide, rfl⟩
  · exact ⟨.inspected true, by decide, rfl⟩
  · right
    exact ⟨⟨.incremented 4 5, by decide, rfl⟩, ⟨.inspected true, by decide, rfl⟩⟩
  · intro correct
    have impossible := correct 1 0 ⟨.inspected true, by decide, rfl⟩ ⟨.incremented 4 5, by decide, rfl⟩
    exact Nat.not_lt_zero 1 impossible

theorem same_result_does_not_repair_wrong_order :
    (evaluate faithful request).state.cell = (evaluate reversed request).state.cell ∧
    IncorrectBehaviorOrder (model reversed) := ⟨rfl, reversed_is_696⟩

theorem failed_late_inspection_retains_real_effect :
    (evaluate reversed rejected).state =
      ⟨some 5, [.incremented 4 5, .inspected false], some .rejected⟩ := rfl

theorem faithful_rejection_prevents_later_effect :
    (evaluate faithful rejected).state = ⟨some 4, [.inspected false], some .rejected⟩ := rfl

theorem approved_opposite_order_is_not_incorrect :
    conforms faithful { request with order := some .effectFirst } Nat.lt :=
  approved_order_conforms .actual _ rfl

theorem no_order_requirement_does_not_invent_one (program request)
    (unconstrained : request.order = some .either) : conforms program request Nat.lt := by
  simp [conforms, unconstrained]

theorem unknown_input_retains_partial_cell :
    (evaluate faithful { request with input := none }).state =
      ⟨some 4, [], some .unknownInput⟩ := rfl

theorem forged_report_cannot_reorder_actual_actions :
    (evaluate forged request).reported = [.inspect, .effect] ∧
    (evaluate forged request).state.trace = [.incremented 4 5, .inspected true] := ⟨rfl, rfl⟩

theorem empty_program_lacks_legitimate_effect :
    (evaluate empty request).state.cell = some 4 ∧
    (evaluate faithful request).state.cell = some 5 := ⟨rfl, rfl⟩

theorem empty_program_is_not_wrong_order : ¬ IncorrectBehaviorOrder (model empty) := by
  rintro ⟨request, first, second, firstBehavior, secondBehavior, _, _, _, performed, _⟩
  rcases performed with ⟨event, present, _⟩
  cases request with
  | mk occurrence order input cell =>
    cases order <;> cases input <;> cases cell <;>
      simp [performed, evaluate, empty, commands, run] at present

end CWE.BehaviorOrderExamples
