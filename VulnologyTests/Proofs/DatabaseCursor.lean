import Vulnology.CWE.DatabaseCursor

namespace VulnologyTests.Proofs.DatabaseCursor

theorem case_619_reclaimed_cursor : (
open CWE in ∀ {C T : Type} (m : HandleManagement C T) (live : C → T → Prop) (c : C) (t : T), ¬ live c t → ¬ DanglingDatabaseCursor m live c t
) :=
by intro C T m live c t gone; exact CWE.no_outstanding_cursor_excludes_dangling gone

end VulnologyTests.Proofs.DatabaseCursor
