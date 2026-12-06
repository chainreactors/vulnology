import Vulnology.Mod.ParameterHandling
import Vulnology.CWE.HandlingProjection
import Vulnology.CWE.CWE234MissingParameterPop

/-! Executable stack cleanup. Results retain both rejection and the actual
stack effect so rejecting after popping caller data cannot appear safe. This
protocol models a calling convention; it does not certify a native ABI. -/
namespace CWE.MissingParameterPopExamples

structure Call where
  arguments : List SyntaxOccurrence
  stack : List Nat
  expected : Nat
  deriving DecidableEq

structure Result where
  requested : Nat
  stack : List Nat
  rejected : Bool
  deriving DecidableEq

def supplied (input : Call) : Nat :=
  (input.arguments.map SyntaxOccurrence.position).eraseDups.length

def Safe (input : Call) (result : Result) : Prop :=
  if result.rejected then result.requested = 0 ∧ result.stack = input.stack
  else result.requested = supplied input ∧ result.stack = input.stack.drop (supplied input)

def fixedCleanup (input : Call) : Result :=
  ⟨input.expected, input.stack.drop input.expected, false⟩

def dynamicCleanup (input : Call) : Result :=
  ⟨supplied input, input.stack.drop (supplied input), false⟩

def repaired (input : Call) : Result :=
  if supplied input = input.expected then fixedCleanup input else ⟨0, input.stack, true⟩

def model (execute : Call → Result) : MissingParameterPop Call Call Result where
  observed := {
    flow := {
      inScope := fun _ => True
      produced := fun input wire => wire = input
      interpret := fun wire outcome => outcome = some (execute wire)
      acceptable := Safe }
    received := fun _ => True
    intended := fun input outcome => ∃ result, outcome = some result ∧ Safe input result
    observes := fun _ wire _ observation =>
      observation = ⟨wire.arguments, (execute wire).requested⟩ }
  rule := fun input => {
    minimum := fun slot => if slot = 0 then input.expected else 0
    maximum := fun slot => if slot = 0 then input.expected else 0
    coherent := fun _ => Nat.le_refl _ }
  expected := Call.expected

def shortCall : Call := ⟨[⟨0, 0⟩], [7, 99], 2⟩
def variadicShort : Call := ⟨[⟨0, 0⟩, ⟨0, 1⟩], [7, 8, 99], 3⟩
def repeatedArgument : Call := ⟨[⟨0, 0⟩, ⟨0, 0⟩], [7, 99], 2⟩
def exhaustedStack : Call := ⟨[⟨0, 0⟩], [7], 2⟩
def exactCall : Call := ⟨[⟨0, 0⟩, ⟨0, 1⟩], [7, 8, 99], 2⟩

theorem fixed_failure_of_shortage {input : Call}
    (missing : ((model fixedCleanup).rule input).Missing input.arguments)
    (short : supplied input < input.expected) :
    FailureToHandleMissingParameter (model fixedCleanup) input := by
  refine ⟨trivial, trivial, input, some (fixedCleanup input),
    ⟨input.arguments, input.expected⟩, rfl, rfl, rfl, ⟨missing, short, rfl⟩, ?_⟩
  rintro ⟨result, same, safe⟩
  cases same
  exact Nat.ne_of_lt short safe.1.symm

theorem short_call : FailureToHandleMissingParameter (model fixedCleanup) shortCall :=
  fixed_failure_of_shortage ⟨0, by decide⟩ (by decide)

theorem caller_data_removed :
    (fixedCleanup shortCall).stack = [] ∧ (dynamicCleanup shortCall).stack = [99] := by decide

theorem variadic_short_call : FailureToHandleMissingParameter (model fixedCleanup) variadicShort :=
  fixed_failure_of_shortage ⟨0, by decide⟩ (by decide)

theorem repeated_argument_still_short :
    FailureToHandleMissingParameter (model fixedCleanup) repeatedArgument :=
  fixed_failure_of_shortage ⟨0, by decide⟩ (by decide)

theorem exhausted_stack : FailureToHandleMissingParameter (model fixedCleanup) exhaustedStack :=
  fixed_failure_of_shortage ⟨0, by decide⟩ (by decide)

theorem exact_call_safe : ¬ FailureToHandleMissingParameter (model fixedCleanup) exactCall := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact ⟨fixedCleanup exactCall, rfl, rfl, rfl⟩

theorem dynamic_all_safe (input : Call) : ¬ FailureToHandleMissingParameter (model dynamicCleanup) input := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact ⟨dynamicCleanup input, rfl, rfl, rfl⟩

def rejectAfterPop (input : Call) : Result := { fixedCleanup input with rejected := true }

theorem rejecting_after_pop_unsafe :
    FailureToHandleMissingParameter (model rejectAfterPop) shortCall := by
  refine ⟨trivial, trivial, shortCall, some (rejectAfterPop shortCall),
    ⟨shortCall.arguments, 2⟩, rfl, rfl, rfl, ⟨⟨0, by decide⟩, by decide, rfl⟩, ?_⟩
  rintro ⟨result, same, safe⟩
  cases same
  exact (by decide : ¬ 2 = 0) safe.1

def unobserved : MissingParameterPop Call Call Result :=
  { model fixedCleanup with observed := { (model fixedCleanup).observed with observes := fun _ _ _ _ => False } }

theorem no_observation : ¬ FailureToHandleMissingParameter unobserved shortCall := by
  rintro ⟨_, _, _, _, _, _, _, impossible, _⟩
  cases impossible

theorem repaired_correct (input : Call) : Safe input (repaired input) := by
  unfold repaired
  split
  next enough =>
    change input.expected = supplied input ∧ input.stack.drop input.expected = input.stack.drop (supplied input)
    exact ⟨enough.symm, congrArg (List.drop · input.stack) enough.symm⟩
  next => exact ⟨rfl, rfl⟩

theorem repaired_all_safe (input : Call) : ¬ FailureToHandleMissingParameter (model repaired) input := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact ⟨repaired input, rfl, repaired_correct input⟩

theorem missing_alone_insufficient :
    ((model dynamicCleanup).rule shortCall).Missing shortCall.arguments ∧
      ¬ FailureToHandleMissingParameter (model dynamicCleanup) shortCall :=
  ⟨⟨0, by decide⟩, dynamic_all_safe shortCall⟩

theorem rejection_preserves_caller :
    (repaired shortCall).rejected = true ∧ (repaired shortCall).requested = 0 ∧
      (repaired shortCall).stack = shortCall.stack := by decide

end CWE.MissingParameterPopExamples
