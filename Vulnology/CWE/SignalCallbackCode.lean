import Vulnology.Theories.Material
import Vulnology.Theories.CallbackBody
import Vulnology.CWE.SignalHandlerCode

namespace CWE.SignalCallback

inductive Error where
  | body (reason : CallbackBody.Error) | missingApproval
  | missingCallee (site : Nat) | ambiguousCallee (site : Nat)
  | missingSequence (site : Nat) | ambiguousSequence (site : Nat)
  deriving DecidableEq

structure Site where
  position : Nat
  callee : Option Nat

structure Code where
  registered : Bool
  sites : List Site
  nonReentrant : List Nat

structure Marks where
  nonReentrant : List Nat
  interruptionUnsafe : List Nat
  intendedOnce : List Nat
  repeatable : List Nat

def Code.model (e : Code) (m : Marks) : SignalHandlerCode Unit Empty Site Nat where
  inScope _ := True
  defined _ := e.registered = true
  contains _ s := s ∈ e.sites
  calls s f := s.callee = some f
  nonReentrantFunction f := f ∈ e.nonReentrant
  nonReentrantSequence s := s.position ∈ m.nonReentrant
  interruptionUnsafe s := s.position ∈ m.interruptionUnsafe
  requiresAtMostOnce _ s := s.position ∈ m.intendedOnce
  canRepeat _ s := s.position ∈ m.repeatable
  associated _ := Empty.elim

structure FunctionReview where
  declaration : Nat
  nonReentrant : Bool
  deriving Lean.FromJson

structure CallApproval extends CallbackBody.Approval where
  callees : List FunctionReview
  deriving Lean.FromJson

def inspectCode (r : CallbackBody.Report) (source sr rr name : String) (p : CallApproval) :
    Except Error Code := do
  let observed ← (CallbackBody.inspect r source sr rr name p.toApproval).mapError Error.body
  let mut sites := []
  let mut nonReentrant := []
  for op in observed.operations do
    match op.kind with
    | .store => sites := ⟨op.span.start_byte, none⟩ :: sites
    | .call =>
      let f := op.target.site
      let reviewed ← CheckedInput.lookupUnique (.missingCallee f) (.ambiguousCallee f) f
        (p.callees.map fun x => (x.declaration, x.nonReentrant))
      if reviewed then nonReentrant := f :: nonReentrant
      sites := ⟨op.span.start_byte, some f⟩ :: sites
  return ⟨observed.member, sites.reverse, nonReentrant⟩

def Code.unsafeCall (e : Code) (s : Site) := s.callee.any (e.nonReentrant.contains ·)

theorem unsafeCall_correct (e : Code) (s : Site) :
    e.unsafeCall s = true ↔ ∃ f, s.callee = some f ∧ f ∈ e.nonReentrant := by
  cases eq : s.callee <;> simp [Code.unsafeCall, eq]

end CWE.SignalCallback
