import Vulnology.CWE.RaceExecution
import Vulnology.CWE.CWE663ConcurrentNonReentrantCall
import Vulnology.CWE.CWE1265UnintendedNestedInvocation
import Vulnology.CWE.ReentrantCallRuntime

/-! Explicit views over successful finite-language transitions. Immutable
identities and the actual archive supply causal ancestry. Returned frames remain
known but do not remain active. No context-ID inequality supplies competition. -/
namespace CWE.ReentrantCallInterpretation

open ReentrantCallRuntime

def invokes (program : Program) (before : Machine) (event : Event) (after : Machine)
    (caller callee : Invocation) (function : Function) (resource : Resource) : Prop :=
  before.failure = none ∧ after = step program before event ∧ after.failure = none ∧
  event = .tick (some caller.id) ∧ active before caller ∧ current before caller = true ∧
  callee = ⟨before.nextId,some caller.id,caller.context,function,resource,caller.depth + 1⟩ ∧
  active after callee ∧
  (program.guarded && nonReentrant function && busyState before resource none) = false ∧
  (lookup before caller.id).any (fun activation => activation.invocation == caller &&
    instruction program caller activation.pc == some (.invoke (some function) (some resource))) = true

instance (program before event after caller callee function resource) :
    Decidable (invokes program before event after caller callee function resource) := by unfold invokes; infer_instance

def ancestorIds (state : Machine) : Nat → Nat → Nat → Bool
  | 0, root, child => root == child
  | fuel + 1, root, child =>
    if root = child then true else match lookup state child with
      | none => false
      | some activation => match activation.invocation.parent with
        | none => false
        | some parent => ancestorIds state fuel root parent

def within (state : Machine) (root child : Invocation) : Prop :=
  known state root ∧ known state child ∧ ancestorIds state state.frames.length root.id child.id = true
instance (state root child) : Decidable (within state root child) := by unfold within; infer_instance

def ordinaryWrite (program : Program) (before : Machine) (event : Event) (after : Machine)
    (frame : Invocation) (resource : Resource) : Prop :=
  before.failure = none ∧ after = step program before event ∧ after.failure = none ∧
  event = .tick (some frame.id) ∧ active before frame ∧ frame.resource = resource ∧
  (program.guarded && busyState before resource (some frame.id)) = false ∧
  (lookup before frame.id).any (fun activation => activation.invocation == frame &&
    (instruction program frame activation.pc == some .snapshot ||
      instruction program frame activation.pc == some .commit || instruction program frame activation.pc == some .restore)) = true
instance (program before event after frame resource) :
    Decidable (ordinaryWrite program before event after frame resource) := by unfold ordinaryWrite; infer_instance

/-- The new replacement frame's entry can itself be the effect. Its identity is
checked in the actual after-state, where that invocation now exists. -/
def writeBy (program : Program) (before : Machine) (event : Event) (after : Machine)
    (frame : Invocation) (resource : Resource) : Prop :=
  ordinaryWrite program before event after frame resource ∨
    match event with
    | .tick (some id) => match lookup before id with
      | some activation => invokes program before event after activation.invocation frame .replacement resource
      | none => False
    | .tick none | .unsupported _ => False

instance (program before event after frame resource) : Decidable (writeBy program before event after frame resource) := by
  unfold writeBy
  cases event with
  | unsupported => infer_instance
  | tick id => cases id with
    | none => infer_instance
    | some id => cases found : lookup before id <;> simp only [found] <;> infer_instance

def sharedChanged (before after : Machine) (resource : Resource) : Prop :=
  before.cells.read resource ≠ after.cells.read resource ∨ before.scratch.read resource ≠ after.scratch.read resource
instance (before after resource) : Decidable (sharedChanged before after resource) := by unfold sharedChanged; infer_instance

def concurrent (program : Program) : ConcurrentInvocation Machine Event Invocation Function Resource where
  step := Step program
  active := active
  invokes := invokes program
  nonReentrantFunction := fun function => nonReentrant function = true
  competing := fun state original competitor =>
    active state original ∧ active state competitor ∧ original.id ≠ competitor.id ∧
      original.resource = competitor.resource
  influences := fun before event after frame resource =>
    sharedChanged before after resource ∧
      (ordinaryWrite program before event after frame resource ∨
        invokes program before event after frame
          ⟨before.nextId,some frame.id,frame.context,.replacement,resource,frame.depth + 1⟩ .replacement resource)

def nested (program : Program) : NestedInvocation Machine Event Invocation Function Resource Nat where
  step := Step program
  active := active
  invokes := invokes program
  nonReentrantFunction := fun function => nonReentrant function = true
  within := within
  believedReentrant := fun caller function =>
    program.believesReentrant = true ∧ caller.function = .sensitive ∧ function = .callback
  expectsUnchanged := fun before caller function resource =>
    program.assumesUnchanged = true ∧ active before caller ∧ caller.function = .sensitive ∧
      function = .callback ∧ caller.resource = resource
  value := fun state resource => state.cells.read resource
  effectBy := writeBy program

theorem guarded_no_overlapping_invocation (program : Program) (before after : Machine) (event : Event)
    (caller callee original : Invocation) (function : Function) (resource : Resource)
    (guarded : program.guarded = true)
    (call : invokes program before event after caller callee function resource)
    (nonReentrantCall : nonReentrant function = true) (originalLive : active before original)
    (originalSensitive : nonReentrant original.function = true) (same : original.resource = resource) : False := by
  rcases call with ⟨_,_,_,_,_,_,_,_,allowed,_⟩
  have busy := active_sensitive_is_busy before original resource none originalLive originalSensitive same (by simp)
  simp [guarded,nonReentrantCall,busy] at allowed

theorem guarded_excludes_concurrent (program : Program) (initial : Machine) (guarded : program.guarded = true) :
    ¬ ConcurrentNonReentrantCall (concurrent program) initial := by
  rintro ⟨history,final,i,j,call,opportunity,caller,original,competitor,function,resource,
    valid,callAt,opportunityAt,before,invoked,sensitive,live,competing,branch⟩
  rcases invoked with ⟨_,_,_,_,_,_,identity,_,_,_⟩
  have originalFunction : original.function = function := congrArg Invocation.function identity
  have originalResource : original.resource = resource := congrArg Invocation.resource identity
  have originalSensitive : nonReentrant original.function = true := by simpa [originalFunction] using sensitive
  rcases competing with ⟨originalLive,competitorLive,different,sameResource⟩
  rcases branch with ⟨child,competingCall⟩ | ⟨changed,write | atomic⟩
  · exact guarded_no_overlapping_invocation program opportunity.before opportunity.after opportunity.event
      competitor child original function resource guarded competingCall sensitive originalLive originalSensitive originalResource
  · rcases write with ⟨_,_,_,_,_,_,allowed,_⟩
    have included : some competitor.id ≠ some original.id := by simpa [ne_comm] using different
    have busy := active_sensitive_is_busy opportunity.before original resource (some competitor.id)
      originalLive originalSensitive originalResource included
    simp [guarded,busy] at allowed
  · exact guarded_no_overlapping_invocation program opportunity.before opportunity.after opportunity.event
      competitor _ original .replacement resource guarded atomic rfl originalLive originalSensitive originalResource

theorem guarded_excludes_nested (program : Program) (initial : Machine) (guarded : program.guarded = true) :
    ¬ UnintendedNestedNonReentrantInvocation (nested program) initial := by
  rintro ⟨history,final,i,j,k,entry,nestedCall,effect,caller,entryFrame,parent,nestedFrame,effectFrame,
    entryFunction,nestedFunction,entryResource,resource,valid,entryAt,nestedAt,effectAt,
    entryBefore,effectAfter,entryCall,belief,assumption,callerLive,entryLive,path,nestedCallFact,sensitive,rest⟩
  rcases assumption with ⟨_,_,callerFunction,_,callerResource⟩
  have originalSensitive : nonReentrant caller.function = true := by simp [callerFunction,nonReentrant]
  exact guarded_no_overlapping_invocation program nestedCall.before nestedCall.after nestedCall.event
    parent nestedFrame caller nestedFunction resource guarded nestedCallFact sensitive callerLive originalSensitive callerResource

theorem absent_belief_excludes_nested (program : Program) (initial : Machine)
    (absent : program.believesReentrant = false) :
    ¬ UnintendedNestedNonReentrantInvocation (nested program) initial := by
  apply no_reentrant_belief_excludes_unintended_nested_call
  intro caller function belief
  have impossible : false = true := absent.symm.trans belief.1
  cases impossible

theorem absent_assumption_excludes_nested (program : Program) (initial : Machine)
    (absent : program.assumesUnchanged = false) :
    ¬ UnintendedNestedNonReentrantInvocation (nested program) initial := by
  apply no_preservation_assumption_excludes_unintended_nested_call
  intro state caller function resource assumption
  have impossible : false = true := absent.symm.trans assumption.1
  cases impossible

end CWE.ReentrantCallInterpretation
