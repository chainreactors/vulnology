import Vulnology.CWE.WriteChoice
import Vulnology.CWE.BufferAccessRules

namespace CWE.WriteChoice

/-- The parent concerns an actual write relative to an intended buffer.
The interpretation links an independently identified invalid position to
this very choice and its established effect. -/
theorem to_787 {m : WriteChoice S A C D V} {s a} (finding : WriteWhatWhereCondition m s a)
    (b : BufferAccess C B) (address : D) (value : V) (buffer : B) (offset : Int)
    (outside : ¬ BufferPositionValid (b.extent buffer) offset)
    (realization : ∀ c, m.available s a c → m.establishes s c address value →
      b.inScope c ∧ b.writes c buffer offset) : ∃ c, OutOfBoundsWrite b c := by
  obtain ⟨c, allowed, effect⟩ := finding.2.2.2.2 address value
  obtain ⟨scope, write⟩ := realization c allowed effect
  exact ⟨c, scope, buffer, offset, write, outside⟩

theorem to_119 {C B : Type} {b : BufferAccess C B} (actual : ∃ c, OutOfBoundsWrite b c) :
    ∃ c, ImproperBufferBounds b c := by
  obtain ⟨c, write⟩ := actual
  exact ⟨c, outOfBoundsWrite_implies_improperBufferBounds write⟩

/-- Even an independently observed bounds violation does not establish
that a second required value can be selected at the reviewed destination. -/
theorem bounds_with_missing_pair {m : WriteChoice S A C D V} {s a} {b : BufferAccess C B} {c}
    (outOfBounds : OutOfBoundsWrite b c) {d v} (denied : ¬ m.CanStore s a d v) :
    OutOfBoundsWrite b c ∧ ImproperBufferBounds b c ∧ ¬ WriteWhatWhereCondition m s a :=
  ⟨outOfBounds, outOfBoundsWrite_implies_improperBufferBounds outOfBounds, excluded_pair d v denied⟩

end CWE.WriteChoice
