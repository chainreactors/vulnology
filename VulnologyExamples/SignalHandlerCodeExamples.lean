import Vulnology.CWE.SignalHandlerCodeBridges
import Vulnology.CWE.CWE831MultipleSignalHandler

/-! Finite typed static AST examples. The function properties below are an
explicit approved interpretation of this toy AST, not claims about a host libc
or a C/POSIX parser. No delivery, scheduler or runtime race is simulated. -/
namespace CWE.SignalHandlerCodeExamples

inductive Handler where
  | cleanup | notify
  deriving DecidableEq

inductive Signal where
  | interrupt | terminate
  deriving DecidableEq

inductive Function where
  | allocator | pureLocal
  deriving DecidableEq

inductive Code where
  | call (callee : Function)
  | nonReentrantSequence
  | nonAtomicShared
  | localPure
  | onceOnlyEffect
  deriving DecidableEq

structure Program where
  cleanup : Option (List Code)
  notify : Option (List Code)
  ordinaryCode : List Code
  associations : List (Signal × Handler)
  repeatable : List Handler
  deriving DecidableEq

def body (program : Program) : Handler → Option (List Code)
  | .cleanup => program.cleanup
  | .notify => program.notify

def model (program : Program) : SignalHandlerCode Handler Signal Code Function where
  inScope := fun _ => True
  defined := fun handler => (body program handler).isSome = true
  contains := fun handler code => ∃ codeList, body program handler = some codeList ∧ code ∈ codeList
  calls := fun code callee => code = .call callee
  nonReentrantFunction := fun callee => callee = .allocator
  nonReentrantSequence := fun code => code = .nonReentrantSequence
  interruptionUnsafe := fun code => code = .nonAtomicShared
  requiresAtMostOnce := fun _ code => code = .onceOnlyEffect
  canRepeat := fun handler _ => handler ∈ program.repeatable
  associated := fun handler signal => (signal,handler) ∈ program.associations

local instance definedDecidable (program : Program) (handler : Handler) :
    Decidable ((model program).defined handler) := by
  change Decidable ((body program handler).isSome = true)
  infer_instance

local instance associatedDecidable (program : Program) (handler : Handler) (signal : Signal) :
    Decidable ((model program).associated handler signal) := by
  change Decidable ((signal,handler) ∈ program.associations)
  infer_instance

local instance repeatDecidable (program : Program) (handler : Handler) (code : Code) :
    Decidable ((model program).canRepeat handler code) := by
  change Decidable (handler ∈ program.repeatable)
  infer_instance

def callProgram : Program := ⟨some [.call .allocator],none,[],[],[]⟩
def secondCallProgram : Program := ⟨some [.call .pureLocal,.call .allocator],none,[],[],[]⟩
def nonCallProgram : Program := ⟨some [.nonAtomicShared],none,[],[],[]⟩
def nonReentrantProgram : Program := ⟨some [.nonReentrantSequence],none,[],[],[]⟩
def safeProgram : Program := ⟨some [.localPure,.call .pureLocal],none,[],
  [(.interrupt,.cleanup),(.terminate,.cleanup)],[]⟩
def repeatedSignalProgram : Program := {safeProgram with
  associations := [(.interrupt,.cleanup),(.interrupt,.cleanup)]}
def distinctHandlersProgram : Program := {safeProgram with
  notify := safeProgram.cleanup
  associations := [(.interrupt,.cleanup),(.terminate,.notify)]}
def ordinaryProgram : Program := ⟨none,none,[.call .allocator],[],[]⟩
def unrelatedBodyProgram : Program := ⟨some [.localPure],some [.call .allocator],[],[],[]⟩
def missingHandlerProgram : Program := {safeProgram with cleanup := none}
def onceOnlyProgram : Program := ⟨some [.onceOnlyEffect],none,[],[],[.cleanup]⟩
def onceOnlyProtectedProgram : Program := {onceOnlyProgram with repeatable := []}

theorem declared_call_needs_no_delivered_signal :
    SignalHandlerNonReentrantCall (model callProgram) .cleanup ∧
    callProgram.associations = [] :=
  ⟨⟨trivial,by decide,.call .allocator,.allocator,⟨[.call .allocator],rfl,by simp⟩,rfl,rfl⟩,rfl⟩

theorem handler_call_is_async_unsafe : SignalHandlerAsyncUnsafe (model callProgram) .cleanup :=
  non_reentrant_handler_call_implies_async_unsafe declared_call_needs_no_delivered_signal.1

theorem later_call_in_body_is_not_ignored :
    SignalHandlerNonReentrantCall (model secondCallProgram) .cleanup :=
  ⟨trivial,by decide,.call .allocator,.allocator,
    ⟨[.call .pureLocal,.call .allocator],rfl,by simp⟩,rfl,rfl⟩

theorem non_atomic_shared_code_is_async_unsafe :
    SignalHandlerAsyncUnsafe (model nonCallProgram) .cleanup :=
  ⟨trivial,by decide,.nonAtomicShared,⟨[.nonAtomicShared],rfl,by simp⟩,Or.inl (Or.inr (Or.inl rfl))⟩

theorem non_reentrant_sequence_need_not_be_a_call :
    SignalHandlerAsyncUnsafe (model nonReentrantProgram) .cleanup :=
  ⟨trivial,by decide,.nonReentrantSequence,⟨[.nonReentrantSequence],rfl,by simp⟩,Or.inl (Or.inl rfl)⟩

theorem no_call_in_non_atomic_shared_code :
    ¬ SignalHandlerNonReentrantCall (model nonCallProgram) .cleanup := by
  rintro ⟨_,_,sequence,callee,⟨codes,same,member⟩,call,_⟩
  have eq : codes = [.nonAtomicShared] := Option.some.inj same.symm
  subst codes
  have code : sequence = .nonAtomicShared := by simpa using member
  change sequence = .call callee at call
  have impossible : Code.nonAtomicShared = .call callee := code.symm.trans call
  cases impossible

theorem safe_local_code_can_handle_two_signals :
    MultipleSignalsSameHandler (model safeProgram) .cleanup :=
  ⟨trivial,by decide,.interrupt,.terminate,by decide,by decide,by decide⟩

theorem pure_interruptible_handler_is_async_safe :
    ¬ SignalHandlerAsyncUnsafe (model safeProgram) .cleanup := by
  rintro ⟨_,_,sequence,⟨codes,same,member⟩,unsafety⟩
  have eq : codes = [.localPure,.call .pureLocal] := Option.some.inj same.symm
  subst codes
  have code : sequence = .localPure ∨ sequence = .call .pureLocal := by simpa using member
  rcases code with rfl | rfl <;>
    simpa [SignalHandlerCode.AsyncUnsafeAt,SignalHandlerCode.AsyncUnsafe,model] using unsafety

theorem repeated_intended_once_code_needs_no_concurrent_call :
    SignalHandlerAsyncUnsafe (model onceOnlyProgram) .cleanup :=
  ⟨trivial,by decide,.onceOnlyEffect,⟨[.onceOnlyEffect],rfl,by simp⟩,
    Or.inr ⟨rfl,by decide⟩⟩

theorem preventing_repeat_preserves_intended_once_code :
    ¬ SignalHandlerAsyncUnsafe (model onceOnlyProtectedProgram) .cleanup := by
  rintro ⟨_,_,sequence,⟨codes,same,member⟩,unsafety⟩
  have eq : codes = [.onceOnlyEffect] := Option.some.inj same.symm
  subst codes
  have code : sequence = .onceOnlyEffect := by simpa using member
  subst sequence
  simpa [SignalHandlerCode.AsyncUnsafeAt,SignalHandlerCode.AsyncUnsafe,model,
    onceOnlyProtectedProgram] using unsafety

theorem safe_handler_has_no_non_reentrant_call :
    ¬ SignalHandlerNonReentrantCall (model safeProgram) .cleanup :=
  fun bad => pure_interruptible_handler_is_async_safe (non_reentrant_handler_call_implies_async_unsafe bad)

theorem repeated_same_signal_is_not_multiple_signals :
    ¬ MultipleSignalsSameHandler (model repeatedSignalProgram) .cleanup := by
  apply one_signal_excludes_multiple_signals
  intro first second left right
  have firstEq : first = .interrupt := by simpa [model,repeatedSignalProgram] using left
  have secondEq : second = .interrupt := by simpa [model,repeatedSignalProgram] using right
  exact firstEq.trans secondEq.symm

theorem identical_bodies_do_not_merge_handler_identity :
    ¬ MultipleSignalsSameHandler (model distinctHandlersProgram) .cleanup := by
  apply one_signal_excludes_multiple_signals
  intro first second left right
  have firstEq : first = .interrupt := by simpa [model,distinctHandlersProgram,safeProgram] using left
  have secondEq : second = .interrupt := by simpa [model,distinctHandlersProgram,safeProgram] using right
  exact firstEq.trans secondEq.symm

theorem ordinary_code_is_not_a_handler_body :
    ¬ SignalHandlerNonReentrantCall (model ordinaryProgram) .cleanup := by
  rintro ⟨_,defined,_⟩
  cases defined

theorem another_handlers_call_cannot_be_borrowed :
    ¬ SignalHandlerNonReentrantCall (model unrelatedBodyProgram) .cleanup := by
  rintro ⟨_,_,sequence,callee,⟨codes,same,member⟩,call,_⟩
  have eq : codes = [.localPure] := Option.some.inj same.symm
  subst codes
  have code : sequence = .localPure := by simpa using member
  change sequence = .call callee at call
  have impossible : Code.localPure = .call callee := code.symm.trans call
  cases impossible

theorem associations_do_not_define_a_missing_handler :
    ¬ MultipleSignalsSameHandler (model missingHandlerProgram) .cleanup := by
  rintro ⟨_,defined,_⟩
  cases defined

theorem exact_callee_is_required :
    ¬ (model safeProgram).nonReentrantFunction .pureLocal := by
  change Function.pureLocal ≠ .allocator
  decide

theorem unrelated_program_associations_cannot_be_borrowed :
    (model safeProgram).associated .cleanup .terminate ∧
    ¬ (model callProgram).associated .cleanup .terminate := by
  constructor <;> decide

end CWE.SignalHandlerCodeExamples
