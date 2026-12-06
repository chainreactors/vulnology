import Vulnology.CWE.DatabaseCursorAvailability

namespace VulnologyTests.Proofs.DatabaseCursorAvailability

theorem case_619_private_cursor_available_to_recipient : (
open CWE in ∀ {C T A : Type} (m : HandleManagement C T) (live : C → T → Prop) (p : PrivateResourceAvailability T A C) (c : C) (t : T) (actor : A), p.intendedOnlyProduct t c → p.untrusted t actor → (live c t → p.available t actor c) → DanglingDatabaseCursor m live c t → TransmissionOfPrivateResources p t
) :=
by intro C T A m live p c t actor privateCursor untrusted recipient dangling; exact CWE.danglingCursor_with_recipient_implies_402 privateCursor untrusted recipient dangling

theorem case_619_private_cursor_without_recipient : (
open CWE in ∀ {C T : Type} (m : HandleManagement C T) (live : C → T → Prop) (c : C) (t : T), DanglingDatabaseCursor m live c t → ∃ p : PrivateResourceAvailability T Unit C, DanglingDatabaseCursor m live c t ∧ p.intendedOnlyProduct t c ∧ p.untrusted t () ∧ ¬ TransmissionOfPrivateResources p t
) :=
by intro C T m live c t dangling; exact CWE.danglingCursor_without_recipient dangling

end VulnologyTests.Proofs.DatabaseCursorAvailability
