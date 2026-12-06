import Vulnology.CWE.ResourceReleaseRules

namespace CWE

/-- The resource carrier denotes database cursor lifetimes. A due, improper close
leaves state for this opened cursor outstanding at the observation. A successful
fetch or a missing explicit close on its own does not establish that state. -/
abbrev DanglingDatabaseCursor (m : HandleManagement Cursor Moment)
    (outstanding : Cursor → Moment → Prop) (c : Cursor) (t : Moment) : Prop :=
  ImproperResourceRelease m.release c t ∧
    (∃ opened, m.release.history.AtOrBefore opened t ∧ m.opened c opened) ∧ outstanding c t

theorem no_outstanding_cursor_excludes_dangling {m : HandleManagement C T} {live : C → T → Prop} {c t}
    (gone : ¬ live c t) : ¬ DanglingDatabaseCursor m live c t :=
  fun h => gone h.2.2

end CWE
