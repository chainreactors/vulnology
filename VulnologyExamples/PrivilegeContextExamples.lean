import Vulnology.CWE.AccessControl
import Vulnology.CWE.CWE270PrivilegeContextSwitch

namespace CWE.PrivilegeContextExamples

inductive Stage where
  | activating
  | completed
  deriving DecidableEq

structure Request where
  source : Nat
  destination : Nat
  sourceRights : List Nat
  destinationRights : List Nat
  deriving DecidableEq

abbrev Switch := Request → Stage → List Nat

def repaired (request : Request) (_ : Stage) : List Nat := request.destinationRights

def stale (request : Request) (_ : Stage) : List Nat := request.sourceRights

def transient (request : Request) : Stage → List Nat
  | .activating => request.sourceRights
  | .completed => request.destinationRights

def excess (request : Request) (_ : Stage) : List Nat := request.sourceRights ++ request.destinationRights

def contextRights (request : Request) (context : Nat) (right : Nat) : Prop :=
  if context = request.source then right ∈ request.sourceRights
  else if context = request.destination then right ∈ request.destinationRights else False

abbrev switching (run : Switch) : PrivilegeContextSwitch Request Nat Stage Unit Nat Nat where
  inScope := fun _ => True
  occurred := fun _ => True
  source := Request.source
  destination := Request.destination
  contextPrivileges := fun request context _ right => contextRights request context right
  contextSphere := fun request context _ right => contextRights request context right
  during := fun _ _ => True
  management := fun request stage => {
    operation := .modify
    inScope := fun _ => True
    expected := fun _ right => right ∈ request.destinationRights
    actual := fun _ right => right ∈ run request stage
    sphere := fun rights actor capability => rights actor capability }

theorem repaired_excludes_switch_error (request) : ¬ PrivilegeContextSwitchError (switching repaired) request :=
  correctContextSwitchManagement_excludes_defect (fun _ _ => rfl)

abbrev lateral : Request := ⟨0, 1, [7], [9]⟩

theorem lateral_authority_differs (run) : (switching run).DifferentAuthority lateral := by
  refine Or.inl ⟨(), 7, ?_⟩
  simp [switching, contextRights, lateral]

theorem stale_context_error : PrivilegeContextSwitchError (switching stale) lateral := by
  refine ⟨trivial, trivial, by decide, lateral_authority_differs _, .completed, (), trivial, trivial, 7, ?_⟩
  simp [switching, stale, lateral]

theorem transient_final_correct (request) : transient request .completed = repaired request .completed := rfl

theorem transient_context_error : PrivilegeContextSwitchError (switching transient) lateral := by
  refine ⟨trivial, trivial, by decide, lateral_authority_differs _, .activating, (), trivial, trivial, 7, ?_⟩
  simp [switching, transient, lateral]

theorem excess_context_error : PrivilegeContextSwitchError (switching excess) lateral := by
  refine ⟨trivial, trivial, by decide, lateral_authority_differs _, .activating, (), trivial, trivial, 7, ?_⟩
  simp [switching, excess, lateral]

theorem missing_destination_right :
    ImproperPrivilegeManagement ((switching stale).management lateral .completed) () := by
  refine ⟨trivial, 9, ?_⟩
  simp [switching, stale, lateral]

theorem identical_context_no_switch (run) (request : Request) :
    ¬ PrivilegeContextSwitchError (switching run) { request with destination := request.source } := by
  rintro ⟨_, _, different, _⟩
  exact different rfl

theorem same_authority_no_switch_defect (run) :
    ¬ PrivilegeContextSwitchError (switching run) ⟨0, 1, [7], [7]⟩ := by
  rintro ⟨_, _, _, (⟨_, _, different⟩ | ⟨_, _, different⟩), _⟩ <;>
    apply different <;> simp [switching, contextRights]

theorem no_switch_no_270 (run request) :
    ¬ PrivilegeContextSwitchError { switching run with occurred := fun _ => False } request := fun h => h.2.1

theorem unobserved_moment_no_270 (run request) :
    ¬ PrivilegeContextSwitchError { switching run with during := fun _ _ => False } request := by
  rintro ⟨_, _, _, _, _, _, impossible, _⟩
  exact impossible

theorem final_only_misses_transient :
    ¬ PrivilegeContextSwitchError { switching transient with during := fun _ stage => stage = .completed } lateral := by
  apply correctContextSwitchManagement_excludes_defect
  intro stage observed
  cases observed
  rfl

end CWE.PrivilegeContextExamples
