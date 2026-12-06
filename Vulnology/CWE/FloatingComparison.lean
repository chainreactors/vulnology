import Vulnology.CWE.Comparison

namespace CWE

/-- The site identifies a floating-point comparison. Both pairs use the same
mathematical units. A possible pair keeps the input and control path fixed
while relating its ideal operands to a feasible rounded representation. -/
structure FloatingComparison (Site Number Operator : Type) where
  comparison : Comparison Site Number Bool
  bothFloating : Site → Prop
  selected : Site → Operator → Prop
  represents : Site → Number × Number → Number × Number → Prop
  evaluate : Operator → Number × Number → Bool
  approved : Site → Number × Number → Bool → Prop

def FloatingComparison.sensitive (m : FloatingComparison S N O) (s : S) (op : O)
    (ideal actual : N × N) : Prop :=
  m.represents s ideal actual ∧ m.approved s ideal (m.evaluate op ideal) ∧
    ¬ m.approved s ideal (m.evaluate op actual)

def FloatingPointComparisonWithIncorrectOperator (m : FloatingComparison S N O) (s : S) : Prop :=
  m.bothFloating s ∧ ∃ op, m.selected s op ∧ m.comparison.Performed s
    (m.evaluate op (m.comparison.left s, m.comparison.right s)) ∧
    ∃ ideal actual, m.sensitive s op ideal actual

theorem FloatingComparison.robust {m : FloatingComparison S N O} {s : S}
    (preserves : ∀ op ideal actual, m.selected s op → m.represents s ideal actual →
      m.approved s ideal (m.evaluate op ideal) → m.approved s ideal (m.evaluate op actual)) :
    ¬ FloatingPointComparisonWithIncorrectOperator m s := by
  rintro ⟨_,op,selected,_,i,a,represented,correct,bad⟩
  exact bad (preserves op i a selected represented correct)

/-- A single observed comparison with an independent expected Boolean. The
caller establishes that these are the ideal and represented operands of the
same computation. The broader site model also permits other feasible runs. -/
def FloatingComparison.observed {N : Type} (ideal actual : N × N) (test : N × N → Bool)
    (expected : Bool) (relevant : Prop) : FloatingComparison Unit N Unit where
  comparison := ⟨fun _ => True, fun _ => True, fun _ => actual.1, fun _ => actual.2,
    fun _ => some (test actual), fun _ => relevant, fun _ _ _ r => r = expected⟩
  bothFloating _ := True
  selected _ _ := True
  represents _ i a := i = ideal ∧ a = actual
  evaluate _ := test
  approved _ _ r := r = expected

theorem FloatingComparison.observed_iff {N : Type} (ideal actual : N × N) (test : N × N → Bool)
    (expected : Bool) (relevant : Prop) :
    FloatingPointComparisonWithIncorrectOperator (observed ideal actual test expected relevant) () ↔
      test ideal = expected ∧ test actual ≠ expected := by
  constructor
  · rintro ⟨_,_,_,_,_,_,⟨rfl,rfl⟩,correct,bad⟩
    exact ⟨correct,bad⟩
  · rintro ⟨correct,bad⟩
    exact ⟨trivial,(),trivial,⟨trivial,trivial,rfl⟩,ideal,actual,⟨rfl,rfl⟩,correct,bad⟩

end CWE
