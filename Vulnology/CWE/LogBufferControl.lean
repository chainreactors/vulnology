import Vulnology.CWE.SecurityRecordingModel
import Vulnology.CWE.ResourceAllocationModel

namespace CWE.LogHandling

variable {Context Record : Type}

def buffer (h : LogHandling Context Record) (context : Context) (initial capacity : Nat)
    (observed : Option Nat) : LimitedResourceControl Nat Unit Unit where
  protocol := {
    step := fun before _ after =>
      before = initial ∧ observed = some after ∧ after = before + h.amount context
    inScope := fun _ _ => h.inScope context
    controlled := fun cells _ => cells ≤ capacity }
  initial := initial
  limited := fun _ => True
  allocation := fun before _ after _ => before < after
  maintenance := fun _ _ _ _ => False

theorem excessiveLog_implies_uncontrolledBuffer {h : LogHandling Context Record} {context}
    {initial capacity : Nat} {observed : Option Nat}
    (excess : LoggingOfExcessiveData h context) (nonempty : 0 < h.amount context)
    (charged : observed = some (initial + h.amount context))
    (budget : ∀ amount, initial + amount ≤ capacity → h.acceptableAmount context amount) :
    ImproperLimitedResourceControl (h.buffer context initial capacity observed) := by
  obtain ⟨scope, _, tooMuch, _⟩ := excess
  exact ⟨[], initial, (), initial + h.amount context, (), .nil _, ⟨rfl, charged, rfl⟩,
    Or.inl (Nat.lt_add_of_pos_right nonempty), trivial, scope, fun within => tooMuch (budget _ within)⟩

theorem boundedLogBuffer_excludes_resourceFailure {h : LogHandling Context Record} {context}
    {initial capacity : Nat} {observed : Option Nat}
    (bounded : ∀ cells, observed = some cells → cells ≤ capacity) :
    ¬ ImproperLimitedResourceControl (h.buffer context initial capacity observed) := by
  rintro ⟨_, _, _, after, _, _, ⟨_, charged, _⟩, _, _, _, uncontrolled⟩
  exact uncontrolled (bounded after charged)

end CWE.LogHandling
