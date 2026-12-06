import Vulnology.CWE.CWE705ControlFlowScoping
import Vulnology.CWE.CWE584ReturnInsideFinally

namespace CWE.ControlResume

/-- A single lexical return site. The binding of the executed cleanup to
this site and both continuation locations is supplied by the caller. -/
structure FinalizerRoute (Block Site Location : Type) where
  syntaxScope : FinallyScope Block Site
  block : Block
  statement : Site
  finalizer : block ∈ syntaxScope.finalizers
  ownedReturn : statement ∈ syntaxScope.returns
  inside : syntaxScope.contains block statement
  taken : Bool
  pending : Option Location
  redirected : Option Location

def FinalizerRoute.observation (r : FinalizerRoute B S L) (task : T) (cause : Trigger C)
    (permitted : Option L → Prop) : Observation T C L :=
  ⟨task, cause, if r.taken then r.redirected else r.pending, permitted⟩

/-- If the pending continuation was permitted, the static child has a
dynamic parent witness precisely on a taken return to a forbidden location. -/
theorem finalizer_transfer_iff (r : FinalizerRoute B S L) (task : T) (cause : Trigger C)
    (permitted : Option L → Prop) (pending : permitted r.pending) :
    ReturnInsideFinally r.syntaxScope ∧
    (IncorrectControlFlowScoping (r.observation task cause permitted).model () ↔
      r.taken = true ∧ ¬ permitted r.redirected) := by
  refine ⟨⟨r.block, r.finalizer, r.statement, r.ownedReturn, r.inside⟩, ?_⟩
  rw [Observation.incorrect_iff]
  cases h : r.taken <;> simp [FinalizerRoute.observation, h, pending]

theorem untaken_finalizer_boundary (r : FinalizerRoute B S L) (task : T) (cause : Trigger C)
    (permitted : Option L → Prop) (pending : permitted r.pending) (untaken : r.taken = false) :
    ReturnInsideFinally r.syntaxScope ∧ ¬ IncorrectControlFlowScoping (r.observation task cause permitted).model () := by
  obtain ⟨child, transfer⟩ := finalizer_transfer_iff r task cause permitted pending
  exact ⟨child, fun parent => by simpa [untaken] using (transfer.mp parent).1⟩

end CWE.ControlResume
