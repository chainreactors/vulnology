import Vulnology.Theories.Material

namespace CWE.CommentIndication

inductive Kind where | bug | incompleteFunctionality | weakness deriving DecidableEq, Lean.FromJson

/-- A completed review classifies each actual comment. A reviewed ordinary
comment has no indication. Unreviewed comments are rejected at admission. -/
structure Assessment (Site : Type) where
  readings : List (Site × Option Kind)

end CWE.CommentIndication

namespace CWE

def SuspiciousComment (a : CommentIndication.Assessment Site) : Prop :=
  ∃ row ∈ a.readings, row.2.isSome = true

instance (a : CommentIndication.Assessment Site) : Decidable (SuspiciousComment a) := by
  unfold SuspiciousComment
  infer_instance

namespace CommentIndication

def sites (a : Assessment Site) : List Site :=
  (a.readings.filter fun row => row.2.isSome).map Prod.fst

theorem sites_iff (a : Assessment Site) : sites a ≠ [] ↔ SuspiciousComment a := by
  simp [sites,SuspiciousComment,List.filter_eq_nil_iff,Option.isSome_iff_ne_none]

theorem readings : (∀ kind : Kind, SuspiciousComment (⟨[(0,some kind)]⟩ : Assessment Nat)) ∧
    ¬ SuspiciousComment (⟨[(0,none)]⟩ : Assessment Nat) := by
  exact ⟨fun kind => ⟨(0,some kind),by simp,rfl⟩,by decide⟩

/-- Actual program behavior is supplied separately from the comment author's claim. -/
theorem suggestion_without_defect : ∃ (a : Assessment Nat) (actualDefect : Nat → Prop),
    SuspiciousComment a ∧ ∀ row ∈ a.readings, ¬ actualDefect row.1 :=
  ⟨⟨[(0,some .bug)]⟩,fun _ => False,readings.1 .bug,fun _ _ h => h⟩

end CommentIndication
end CWE
