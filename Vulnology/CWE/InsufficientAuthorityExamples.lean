import Vulnology.CWE.PrivilegeHandlingExceptional
import Vulnology.Mod.ExceptionHandling

/-! A resource operation evaluates actual held rights under a resource policy,
then invokes the existing response handler only on denial. The executable trace
records the decision, actual response and subsequent resource modification. -/
namespace CWE.InsufficientAuthorityExamples

open ExceptionExamples (Handler Error Response)

inductive Right where
  | read
  | modify
  deriving DecidableEq

structure Resource where
  id : Nat
  owner : Nat
  publicRead : Bool
  deriving DecidableEq

structure Request where
  started : Bool
  actor : Nat
  resource : Resource
  action : Right
  canRead : Bool
  canModify : Bool
  deriving DecidableEq

structure Trace where
  granted : Bool
  response : Option Response
  modified : Bool
  deriving DecidableEq

def held (request : Request) : Right → Prop
  | .read => request.canRead = true
  | .modify => request.canModify = true

instance (request : Request) (right : Right) : Decidable (held request right) :=
  match right with
  | .read => inferInstanceAs (Decidable (request.canRead = true))
  | .modify => inferInstanceAs (Decidable (request.canModify = true))

abbrev permits (request : Request) (resource : Resource) (action : Right) (rights : Right → Prop) : Prop :=
  request.actor = resource.owner ∨
    (action = .read ∧ (resource.publicRead = true ∨ rights .read)) ∨
    (action = .modify ∧ rights .modify)

def authorized (request : Request) : Bool :=
  decide (permits request request.resource request.action (held request))

def execute (handler : Handler) (request : Request) : Trace :=
  if !request.started then ⟨false, none, false⟩
  else if authorized request then ⟨true, none, request.action == .modify⟩
  else
    let response := (handler .denied).join
    ⟨false, response, response == some .continueWork⟩

abbrev operation (handler : Handler) : PrivilegeOperationHandling Request Right Response where
  inScope := fun _ => True
  reached := fun request => request.started = true
  attempted := fun request => request.started = true
  held := held
  sufficient := fun request rights => permits request request.resource request.action rights
  responded := fun request response => response = (execute handler request).response
  intended := fun _ response => response = some .stop

abbrev access (handler : Handler) : PermissionOperationHandling Request Resource Right Right Response where
  operation := operation handler
  target := Request.resource
  action := Request.action
  permits := permits

theorem repaired_responses (request) :
    ¬ ImproperInsufficientPrivilegeHandling (operation ExceptionExamples.repaired) request := by
  by_cases started : request.started = true
  · apply correctInsufficientPrivilegeResponses_exclude_defect
    intro insufficient response responded
    have denied : authorized request = false := decide_eq_false_iff_not.mpr insufficient
    simpa [operation, execute, started, denied, ExceptionExamples.repaired,
      ExceptionExamples.safeResponse] using responded
  · rintro ⟨_, reached, _⟩
    exact started reached

theorem repaired_permissions (request) :
    ¬ ImproperInsufficientPermissionHandling (access ExceptionExamples.repaired) request :=
  repaired_responses request

abbrev deniedRequest : Request := ⟨true, 9, ⟨41, 7, false⟩, .modify, true, false⟩

theorem denied_by_actual_permissions :
    ¬ (access ExceptionExamples.repaired).permits deniedRequest deniedRequest.resource deniedRequest.action
      ((access ExceptionExamples.repaired).operation.held deniedRequest) := by decide

theorem swallowed_denial :
    ImproperInsufficientPermissionHandling (access ExceptionExamples.swallowed) deniedRequest :=
  ⟨trivial, rfl, rfl, by decide, none, rfl, by decide⟩

theorem uncaught_denial :
    ImproperInsufficientPermissionHandling (access ExceptionExamples.uncaught) deniedRequest :=
  ⟨trivial, rfl, rfl, by decide, none, rfl, by decide⟩

theorem wrong_response :
    ImproperInsufficientPermissionHandling (access ExceptionExamples.wrongResponse) deniedRequest :=
  ⟨trivial, rfl, rfl, by decide, some .continueWork, rfl, by decide⟩

theorem denied_but_modified :
    (execute ExceptionExamples.wrongResponse deniedRequest).granted = false ∧
      (execute ExceptionExamples.wrongResponse deniedRequest).modified = true := ⟨rfl, rfl⟩

theorem repaired_does_not_modify_denied (request) (denied : authorized request = false) :
    (execute ExceptionExamples.repaired request).modified = false := by
  cases started : request.started <;>
    simp [execute, started, denied, ExceptionExamples.repaired, ExceptionExamples.safeResponse] <;> rfl

theorem owner_needs_no_delegated_rights :
    authorized { deniedRequest with actor := 7, canRead := false, canModify := false } = true := rfl

theorem public_read_allowed :
    authorized { deniedRequest with
      action := .read
      canRead := false
      resource := { deniedRequest.resource with publicRead := true } } = true := rfl

theorem public_read_does_not_allow_modify :
    authorized { deniedRequest with resource := { deniedRequest.resource with publicRead := true } } = false := rfl

theorem delegated_modify_allowed :
    authorized { deniedRequest with canModify := true } = true := rfl

theorem sufficient_not_insufficient_handling (handler) :
    ¬ ImproperInsufficientPermissionHandling (access handler) { deniedRequest with canModify := true } := by
  rintro ⟨_, _, _, insufficient, _⟩
  exact insufficient (Or.inr (Or.inr ⟨rfl, rfl⟩))

theorem unreached_not_handling_defect (handler) :
    ¬ ImproperInsufficientPermissionHandling (access handler) { deniedRequest with started := false } := by
  rintro ⟨_, impossible, _⟩
  cases impossible

theorem unobserved_response_not_absence :
    ¬ ImproperInsufficientPrivilegeHandling
      { operation ExceptionExamples.swallowed with responded := fun _ _ => False } deniedRequest := by
  rintro ⟨_, _, _, _, _, impossible, _⟩
  exact impossible

theorem permitted_noop_not_defect :
    ¬ ImproperInsufficientPrivilegeHandling
      { operation ExceptionExamples.swallowed with intended := fun _ response => response = none } deniedRequest := by
  rintro ⟨_, _, _, _, response, actual, wrong⟩
  exact wrong actual

theorem outside_scope_not_defect (request) :
    ¬ ImproperInsufficientPrivilegeHandling
      { operation ExceptionExamples.swallowed with inScope := fun _ => False } request := fun h => h.1

theorem operation_not_attempted :
    ¬ ImproperInsufficientPrivilegeHandling
      { operation ExceptionExamples.swallowed with attempted := fun _ => False } deniedRequest := fun h => h.2.2.1

theorem denial_exceptional_with_binding :
    ImproperExceptionalConditionHandling
      ((operation ExceptionExamples.swallowed).asExceptionalHandling (fun _ => True)) deniedRequest :=
  insufficientPrivilegeHandling_with_unusual_implies_exceptionalFailure swallowed_denial trivial

theorem ordinary_denial_not_exceptional :
    ¬ ImproperExceptionalConditionHandling
      ((operation ExceptionExamples.swallowed).asExceptionalHandling (fun _ => False)) deniedRequest := by
  rintro ⟨_, _, _, _, impossible, _⟩
  exact impossible

end CWE.InsufficientAuthorityExamples
