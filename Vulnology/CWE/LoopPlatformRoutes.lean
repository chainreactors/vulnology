import Vulnology.Theories.Material
import Vulnology.CWE.CWE1050LoopPlatformResources

namespace CWE.LoopPlatform

/-- One possible path from an operation to a reviewed terminal. Multiple
paths can start at the same element; resource kinds belong to the terminal. -/
structure Route (Name Resource : Type) where
  operation : Name
  via : List Name
  resources : List Resource
  deriving DecidableEq, Lean.FromJson

def Route.next (r : Route N R) : Option (Route N R) :=
  match r.via with
  | [] => none
  | operation :: rest => some ⟨operation, rest, r.resources⟩

abbrev Route.step (a b : Route N R) := a.next = some b

abbrev Route.terminal (r : Route N R) (resource : R) :=
  r.via = [] ∧ resource ∈ r.resources

private theorem Route.step_resources {a b : Route N R} (h : a.step b) :
    a.resources = b.resources := by
  cases a with | mk op via rs =>
    cases via <;> simp [step, next] at h
    subst b
    rfl

private theorem Route.reaches_resources {a b : Route N R} (h : Reaches Route.step a b) :
    a.resources = b.resources := by
  rcases h with rfl | calls
  · rfl
  · induction calls with
    | single hop => exact step_resources hop
    | tail _ hop ih => exact ih.trans (step_resources hop)

private theorem Route.reaches_terminal (op : N) (via : List N) (rs : List R) :
    ∃ stop, Reaches Route.step (⟨op, via, rs⟩ : Route N R) stop ∧
      stop.via = [] ∧ stop.resources = rs := by
  induction via generalizing op with
  | nil => exact ⟨_, Or.inl rfl, rfl, rfl⟩
  | cons name rest ih =>
    obtain ⟨stop, reach, empty, same⟩ := ih name
    have hop : Route.step (⟨op, name :: rest, rs⟩ : Route N R) ⟨name, rest, rs⟩ := rfl
    refine ⟨stop, Or.inr ?_, empty, same⟩
    rcases reach with rfl | calls
    · exact .single hop
    · exact (Relation.TransGen.single hop).trans calls

theorem Route.consumer_iff (r : Route N R) :
    (∃ stop resource, Reaches Route.step r stop ∧ stop.terminal resource) ↔
      r.resources ≠ [] := by
  constructor
  · rintro ⟨stop, resource, reach, _, member⟩ empty
    rw [← reaches_resources reach, empty] at member
    exact List.not_mem_nil member
  · intro nonempty
    obtain ⟨resource, member⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨stop, reach, empty, same⟩ := reaches_terminal r.operation r.via r.resources
    exact ⟨stop, resource, reach, empty, same ▸ member⟩

end CWE.LoopPlatform
