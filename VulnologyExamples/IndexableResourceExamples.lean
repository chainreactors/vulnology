import Vulnology.CWE.IndexableResourceControl

namespace CWE.IndexableResourceExamples

/-- Per-open-file record boundary. Position `size` is legal for appending a
record, while reading always requires an existing record. -/
inductive Action where
  | read | append
  deriving DecidableEq

def recordWithin (size : Nat) : Action → Nat → Prop
  | .read, position => position < size
  | .append, position => position = size

/-- The state is the current record count. The selected file version and
operation are fixed by the implementation, independently of the boundary. -/
def file (selected : Nat) (action : Action) (position : Nat) (admitted : Bool) :
    IndexableResource Nat Nat Action Nat where
  inScope _ version := version = 7
  effective _ version op pos := version = selected ∧ op = action ∧ pos = position ∧ admitted = true
  within size _ op pos := recordWithin size op pos

theorem file_iff (selected size position : Nat) (action : Action) (admitted : Bool) :
    IncorrectAccessOfIndexableResource (file selected action position admitted) size ↔
      selected = 7 ∧ admitted = true ∧ ¬ recordWithin size action position := by
  constructor
  · rintro ⟨version, op, pos, scope, ⟨rfl, rfl, rfl, enabled⟩, outside⟩
    exact ⟨scope, enabled, outside⟩
  · rintro ⟨scope, enabled, outside⟩
    exact ⟨selected, action, position, scope, ⟨rfl, rfl, rfl, enabled⟩, outside⟩

theorem file_read_at_end : IncorrectAccessOfIndexableResource (file 7 .read 3 true) 3 :=
  (file_iff ..).mpr ⟨rfl, rfl, Nat.lt_irrefl _⟩

theorem file_append_at_end : ¬ IncorrectAccessOfIndexableResource (file 7 .append 3 true) 3 :=
  fun wrong => ((file_iff ..).mp wrong).2.2 rfl

theorem file_read_last_record : ¬ IncorrectAccessOfIndexableResource (file 7 .read 2 true) 3 :=
  fun wrong => ((file_iff ..).mp wrong).2.2 (by decide : 2 < 3)

theorem denied_read : ¬ IncorrectAccessOfIndexableResource (file 7 .read 3 false) 3 := by
  intro wrong
  cases ((file_iff ..).mp wrong).2.1

theorem other_version : ¬ IncorrectAccessOfIndexableResource (file 8 .read 3 true) 3 := by
  intro wrong
  exact (by decide : (8 : Nat) ≠ 7) ((file_iff ..).mp wrong).1

/-- Truncating the file changes the boundary for the same effective operation. -/
def truncate (size : Nat) (_ : Unit) (next : Nat) : Prop := size = 4 ∧ next = 3

theorem truncate_exposes_previously_valid_read :
    ¬ IncorrectAccessOfIndexableResource (file 7 .read 3 true) 4 ∧
      ImproperResourceControl ((file 7 .read 3 true).protocol truncate) 4 := by
  refine ⟨fun wrong => ((file_iff ..).mp wrong).2.2 (by decide : 3 < 4), ?_⟩
  apply (IndexableResource.resourceControl_iff_reachable_indexableAccess _ truncate _).mpr
  exact ⟨[()], 3, .cons ⟨rfl, rfl⟩ (.nil _), file_read_at_end⟩

theorem stationary_safe :
    ¬ ImproperResourceControl ((file 7 .read 3 true).protocol (fun _ (_ : Unit) _ => False)) 4 := by
  rw [IndexableResource.resourceControl_iff_reachable_indexableAccess]
  rintro ⟨_, state, run, wrong⟩
  cases run with
  | nil => exact truncate_exposes_previously_valid_read.1 wrong
  | cons impossible _ => exact impossible.elim

end CWE.IndexableResourceExamples
