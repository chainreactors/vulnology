import Vulnology.Theories.SecurityComparison

namespace CWE.UIInterpretation

/-- A single input includes the displayed text, user, release and interaction.
A subsequent choice supplied by the user is a distinct source of resolution. -/
structure Model (Input Meaning : Type) where
  candidate : Input → Meaning → Prop
  atLeastAsSecure : Input → Meaning → Meaning → Prop
  selectedByUI : Input → Option Meaning
  prompted : Input → Meaning → Prop

end CWE.UIInterpretation

namespace CWE

variable {I A : Type}

def MultipleInterpretationsOfUIInput (m : UIInterpretation.Model I A) (i : I) : Prop :=
  ∃ selected, m.selectedByUI i = some selected ∧ m.candidate i selected ∧
    SecurityComparison.StrongerAvailable (m.candidate i) (m.atLeastAsSecure i) selected ∧ ¬ m.prompted i selected

namespace UIInterpretation

theorem distinct_candidate {m : Model I A} {i} (gap : MultipleInterpretationsOfUIInput m i) :
    ∃ selected safer, m.selectedByUI i = some selected ∧ m.candidate i selected ∧
      m.candidate i safer ∧ selected ≠ safer := by
  obtain ⟨selected, actual, possible, ⟨safer, available, better, reverse⟩, _⟩ := gap
  exact ⟨selected, safer, actual, possible, available, fun same => reverse (same ▸ better)⟩

theorem prompted {m : Model I A} {i} (offered : ∀ a, m.selectedByUI i = some a → m.prompted i a) :
    ¬ MultipleInterpretationsOfUIInput m i := fun ⟨a, selected, _, _, absent⟩ => absent (offered a selected)

inductive Resolver where | product | user
  deriving DecidableEq

structure Assessment where
  candidates : List String
  comparisons : List (String × String)
  selection : Option (Resolver × String)
  prompts : List String

def Assessment.model (e : Assessment) : Model Unit String where
  candidate _ a := a ∈ e.candidates
  atLeastAsSecure _ a b := (a,b) ∈ e.comparisons
  selectedByUI _ := match e.selection with | some (.product,a) => some a | _ => none
  prompted _ a := a ∈ e.prompts

def Assessment.gap (e : Assessment) : Prop :=
  match e.selection with
  | some (.product,a) => a ∈ e.candidates ∧
    (∃ b ∈ e.candidates, (b,a) ∈ e.comparisons ∧ (a,b) ∉ e.comparisons) ∧ a ∉ e.prompts
  | _ => False

theorem Assessment.gap_iff (e : Assessment) : MultipleInterpretationsOfUIInput e.model () ↔ e.gap := by
  cases e with
  | mk candidates comparisons selection prompts =>
    cases selection with
    | none => simp [MultipleInterpretationsOfUIInput, model, gap]
    | some pair => rcases pair with ⟨resolver, a⟩; cases resolver <;>
        simp [MultipleInterpretationsOfUIInput, model, gap, SecurityComparison.StrongerAvailable]

instance (e : Assessment) : Decidable (MultipleInterpretationsOfUIInput e.model ()) := by
  letI : Decidable e.gap := by
    unfold Assessment.gap
    split <;> infer_instance
  exact decidable_of_iff _ e.gap_iff.symm

end UIInterpretation
end CWE
