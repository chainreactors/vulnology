import Vulnology.CWE.CWE705ControlFlowScoping
import Vulnology.CWE.CWE691ControlFlowManagement

namespace CWE.ControlResume

/-- Observe the first continuation only. A known stop has an empty path. -/
def paths (m : Model R T C L) : ControlFlow.Model R T (Trigger C) L where
  inScope := m.inScope
  specified := m.specified
  performs r t cause p := ∃ d, m.performs r t cause d ∧ p = d.toList
  conforms r t cause p := ∃ d, m.conforms r t cause d ∧ p = d.toList

private theorem same_destination {x y : Option L} (eq : x.toList = y.toList) : x = y := by
  cases x <;> cases y <;> simp_all

theorem incorrect_iff_unexpected_path {m : Model R T C L} {r} :
    IncorrectControlFlowScoping m r ↔ InsufficientControlFlowManagement (paths m) r := by
  constructor
  · rintro ⟨scope, task, cause, dest, spec, reached, wrong⟩
    refine ⟨scope, task, cause, dest.toList, spec, ⟨dest, reached, rfl⟩, ?_⟩
    rintro ⟨other, allowed, eq⟩
    exact wrong (same_destination eq ▸ allowed)
  · rintro ⟨scope, task, cause, path, spec, ⟨dest, reached, rfl⟩, wrong⟩
    exact ⟨scope, task, cause, dest, spec, reached, fun ok => wrong ⟨dest, ok, rfl⟩⟩

end CWE.ControlResume
