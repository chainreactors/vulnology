import Vulnology.CWE.CommentIndication

namespace VulnologyTests.Proofs.CommentIndication

theorem case_546_indication_kinds : (
open CWE CWE.CommentIndication in (∀ kind : Kind, SuspiciousComment (⟨[(0,some kind)]⟩ : Assessment Nat)) ∧ ¬ SuspiciousComment (⟨[(0,none)]⟩ : Assessment Nat)
) :=
CWE.CommentIndication.readings

theorem case_546_suggestion_without_defect : (
open CWE CWE.CommentIndication in ∃ (a : Assessment Nat) (actualDefect : Nat → Prop), SuspiciousComment a ∧ ∀ row ∈ a.readings, ¬ actualDefect row.1
) :=
CWE.CommentIndication.suggestion_without_defect

end VulnologyTests.Proofs.CommentIndication
