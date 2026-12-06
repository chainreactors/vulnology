import Vulnology.Theories.Material
import Vulnology.CWE.LiteralDelivery

namespace CWE.LiteralDelivery

inductive CodeBoundary where | dynamic | saved
  deriving DecidableEq, BEq, Lean.FromJson

def CodeBoundary.use : CodeBoundary → CodeUse | .dynamic => .dynamicEvaluation | .saved => .savedExecutable
def CodeBoundary.other : CodeBoundary → CodeBoundary | .dynamic => .saved | .saved => .dynamic

/-- Reuse the existing input, produced frame, receiver interpretation and intent.
The reached context is the consumer which actually handled this frame. -/
abbrev Observation.codeAt (o : Observation .expression) (b : CodeBoundary) (special : String → Frame → Prop) :
    CodeFlow String Frame Frame :=
  ⟨o.elements special, fun _ => b.use, fun i w actual => actual = b.use ∧ (o.elements special).flow.produced i w⟩

def CodeBoundary.injected (b : CodeBoundary) (flow : CodeFlow String Frame Frame) (i : String) : Prop :=
  match b with | .dynamic => DynamicCodeInjection flow i | .saved => SavedCodeInjection flow i

/-- Preserving the operand and intended control excludes injection at the
observed consumer even when the input contains special punctuation. -/
theorem preserved_at {o : Observation .expression} (kept : o.preserves) (b : CodeBoundary)
    (special : String → Frame → Prop) :
    (o.codeAt b special).reaches o.input o.wire b.use ∧
    ¬ (o.codeAt b special).reaches o.input o.wire b.other.use ∧
    ¬ b.injected (o.codeAt b special) o.input := by
  have noCode : ¬ CodeInjection (o.codeAt b special) o.input := by
    simpa [CodeInjection, InjectionInContext, Observation.codeAt, Observation.code] using (code_preserved kept special).2
  refine ⟨⟨rfl,rfl,rfl⟩, ?_, ?_⟩
  · cases b <;> rintro ⟨h,_⟩ <;> cases h
  · cases b <;> exact fun wrong => noCode wrong.1

structure CodeBatch where
  boundary : CodeBoundary
  labels : List String
  observations : List (Observation .expression)
  complete : observations.map Observation.input = labels
  preserved : ∀ o ∈ observations, o.preserves

/-- Every member of the actual upstream domain has a witnessed consumer and
interpretation. A different sink is never obtained by relabelling that witness. -/
def CodeBatch.defended (e : CodeBatch) (b : CodeBoundary) : Prop :=
  e.boundary = b ∧ ∀ i ∈ e.labels, ∃ o ∈ e.observations, o.input = i ∧ o.preserves ∧
    ∀ special, (o.codeAt e.boundary special).reaches i o.wire b.use ∧
      ¬ (o.codeAt e.boundary special).reaches i o.wire b.other.use ∧
      ¬ b.injected (o.codeAt e.boundary special) i

theorem CodeBatch.defended_iff (e : CodeBatch) (b : CodeBoundary) : e.defended b ↔ e.boundary = b := by
  refine ⟨And.left, ?_⟩
  rintro rfl
  refine ⟨rfl, ?_⟩
  intro i inside
  rw [← e.complete] at inside
  obtain ⟨o, member, rfl⟩ := List.mem_map.mp inside
  exact ⟨o, member, rfl, e.preserved o member, preserved_at (e.preserved o member) e.boundary⟩

end CWE.LiteralDelivery
