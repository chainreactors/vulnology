import Vulnology.Theories.Material
import Vulnology.CWE.SignalCallbackCode
import Vulnology.CWE.CWE828SignalAsyncUnsafe
import Vulnology.Theories.CheckedAssessment

namespace CWE.SignalCallback.Async

structure Review where
  position : Nat
  nonReentrant : Bool
  interruptionUnsafe : Bool
  intendedOnce : Bool
  repeatable : Bool
  deriving Lean.FromJson

structure Approval extends CallApproval where
  sequences : List Review
  deriving Lean.FromJson

structure Evidence where
  code : Code
  marks : Marks

def inspect (r : CallbackBody.Report) (source sr rr name : String) (p : Option Approval) :
    Except Error Evidence := do
  let policy ← CheckedInput.require .missingApproval p
  let e ← inspectCode r source sr rr name policy.toCallApproval
  let keys := policy.sequences.map fun s => (s.position, s)
  let rows ← e.sites.mapM fun s =>
    CheckedInput.lookupUnique (.missingSequence s.position) (.ambiguousSequence s.position) s.position keys
  let marked := fun (flag : Review → Bool) => (rows.filter flag).map Review.position
  return ⟨e, ⟨marked Review.nonReentrant, marked Review.interruptionUnsafe,
    marked Review.intendedOnce, marked Review.repeatable⟩⟩

def check (e : Evidence) := e.code.registered && e.code.sites.any fun s =>
  e.marks.nonReentrant.contains s.position || e.marks.interruptionUnsafe.contains s.position ||
    e.code.unsafeCall s || (e.marks.intendedOnce.contains s.position && e.marks.repeatable.contains s.position)

abbrev Evidence.model (e : Evidence) := e.code.model e.marks

theorem correct (e : Evidence) : check e = true ↔ SignalHandlerAsyncUnsafe e.model () := by
  simp [check, SignalHandlerAsyncUnsafe, SignalHandlerCode.AsyncUnsafeAt, SignalHandlerCode.AsyncUnsafe,
    Evidence.model, Code.model, List.any_eq_true, unsafeCall_correct, or_assoc]

def assess (r source sr rr name p) := (inspect r source sr rr name p).map check

theorem positive_iff (r source sr rr name p) : assess r source sr rr name p = .ok true ↔
    ∃ e, inspect r source sr rr name p = .ok e ∧ SignalHandlerAsyncUnsafe e.model () :=
  CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source sr rr name p) : assess r source sr rr name p = .ok false ↔
    ∃ e, inspect r source sr rr name p = .ok e ∧ ¬ SignalHandlerAsyncUnsafe e.model () :=
  CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r source sr rr name p err) : assess r source sr rr name p = .error err ↔
    inspect r source sr rr name p = .error err := CheckedAssessment.error_iff _ _ _

end CWE.SignalCallback.Async
