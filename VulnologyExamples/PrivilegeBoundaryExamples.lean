import Vulnology.Mod.PrivilegeReductionBoundary

namespace CWE.PrivilegeBoundaryExamples

structure Request where
  before : List Nat
  caller : List Nat
  needed : List Nat
  transferred : Bool
  completed : Bool
  deriving DecidableEq

structure Trace where
  atBoundary : List Nat
  final : List Nat
  deriving DecidableEq

def restored (request : Request) : List Nat :=
  request.before.filter (fun right => decide (right ∈ request.caller))

def repaired (request : Request) : Trace :=
  let rights := restored request
  ⟨rights, rights⟩

def lateRestore (request : Request) : Trace := ⟨request.before, restored request⟩

def omitted (request : Request) : Trace := ⟨request.before, request.before⟩

def rootOnly (request : Request) : Trace :=
  let rights := request.before.filter (fun right => decide (right ≠ 0))
  ⟨rights, rights⟩

abbrev boundary (run : Request → Trace) : PrivilegeReductionBoundary Request Nat where
  inScope := fun _ => True
  reached := fun _ => True
  heldBefore := fun request right => right ∈ request.before
  mustDrop := fun request right => ¬ right ∈ request.caller
  retained := fun request right => right ∈ (run request).atBoundary

abbrev handoff (run : Request → Trace) : PrivilegedResourceHandoff Request Unit Unit Nat where
  boundary := boundary run
  recipient := fun _ => ()
  target := fun _ => ()
  transferred := fun request => request.transferred = true
  recipientAuthority := fun request _ right => right ∈ request.caller
  carried := fun request _ right => right ∈ (run request).atBoundary

abbrev operationExit (run : Request → Trace) : PrivilegedOperationExit Request Unit Nat where
  boundary := boundary run
  operation := fun _ => ()
  completed := fun request _ => request.completed = true
  requiredForOperation := fun request _ right => right ∈ request.needed
  invokingAuthority := fun request right => right ∈ request.caller

theorem repaired_removes_residual (request right) : ¬ (boundary repaired).Residual request right := by
  rintro ⟨_, mustDrop, retained⟩
  exact mustDrop (of_decide_eq_true (List.mem_filter.mp retained).2)

theorem repaired_excludes_handoff (request) : ¬ PrivilegeDropBeforeHandoffFailure (handoff repaired) request :=
  noResidualPrivileges_excludes_handoffFailure (repaired_removes_residual request)

theorem repaired_excludes_exit (request) : ¬ LeastPrivilegeViolation (operationExit repaired) request :=
  noResidualPrivileges_excludes_operationExitFailure (repaired_removes_residual request)

theorem restored_exact_membership (request right) :
    right ∈ restored request ↔ right ∈ request.before ∧ right ∈ request.caller := by
  simp [restored]

abbrev elevated : Request := ⟨[0, 7, 42], [42], [0, 7], true, true⟩

theorem omitted_handoff : PrivilegeDropBeforeHandoffFailure (handoff omitted) elevated :=
  ⟨trivial, trivial, rfl, 0, ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

theorem omitted_exit : LeastPrivilegeViolation (operationExit omitted) elevated :=
  ⟨trivial, trivial, rfl, 0, ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

theorem supplementary_privilege_at_handoff : PrivilegeDropBeforeHandoffFailure (handoff rootOnly) elevated :=
  ⟨trivial, trivial, rfl, 7, ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

theorem supplementary_privilege_at_exit : LeastPrivilegeViolation (operationExit rootOnly) elevated :=
  ⟨trivial, trivial, rfl, 7, ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

theorem late_final_state_is_repaired (request) : (lateRestore request).final = (repaired request).final := rfl

theorem late_handoff_still_defective : PrivilegeDropBeforeHandoffFailure (handoff lateRestore) elevated :=
  ⟨trivial, trivial, rfl, 0, ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

theorem late_exit_still_defective : LeastPrivilegeViolation (operationExit lateRestore) elevated :=
  ⟨trivial, trivial, rfl, 0, ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

theorem no_handoff_no_271 :
    ¬ PrivilegeDropBeforeHandoffFailure (handoff omitted) { elevated with transferred := false } := by
  rintro ⟨_, _, impossible, _⟩
  cases impossible

theorem no_handoff_can_have_272 :
    LeastPrivilegeViolation (operationExit omitted) { elevated with transferred := false } :=
  ⟨trivial, trivial, rfl, 0, ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

theorem no_completion_no_272 :
    ¬ LeastPrivilegeViolation (operationExit omitted) { elevated with completed := false } := by
  rintro ⟨_, _, impossible, _⟩
  cases impossible

theorem no_completion_can_have_271 :
    PrivilegeDropBeforeHandoffFailure (handoff omitted) { elevated with completed := false } :=
  ⟨trivial, trivial, rfl, 0, ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

theorem not_carried_no_271 :
    ¬ PrivilegeDropBeforeHandoffFailure { handoff omitted with carried := fun _ _ _ => False } elevated := by
  rintro ⟨_, _, _, _, _, _, impossible⟩
  exact impossible

theorem unrelated_privilege_no_272 :
    ¬ LeastPrivilegeViolation (operationExit omitted) { elevated with needed := [] } := by
  rintro ⟨_, _, _, _, _, impossible, _⟩
  cases impossible

theorem permitted_delegation_no_271 :
    ¬ PrivilegeDropBeforeHandoffFailure
      { handoff omitted with boundary := { boundary omitted with mustDrop := fun _ _ => False } } elevated := by
  rintro ⟨_, _, _, _, ⟨_, impossible, _⟩, _⟩
  exact impossible

theorem no_new_elevation_no_272 :
    ¬ LeastPrivilegeViolation (operationExit omitted) { elevated with caller := elevated.before } := by
  rintro ⟨_, _, _, _, ⟨before, _, _⟩, _, missing⟩
  exact missing before

theorem invoking_right_retained : 42 ∈ (repaired elevated).atBoundary := by decide

end CWE.PrivilegeBoundaryExamples
