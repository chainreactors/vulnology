import Vulnology.CWE.InformationChoice

namespace CWE.InformationChoice

/-- A measure is the set of approved assurance properties for one dimension.
Strict inclusion can hold in one dimension even if another favors the opposite source. -/
structure Rating where
  verification : List String
  trust : List String
  resistance : List String

def Rating.properties (r : Rating) : Dimension → List String
  | .verification => r.verification
  | .trust => r.trust
  | .resistance => r.resistance

structure Provider where
  origin : String
  information : String
  rating : Rating

/-- The caller supplies both records in actual-selection order. -/
structure Pair where
  used : Provider
  other : Provider

def Pair.model (q : Pair) : InformationChoice Bool String String String where
  origin b := (if b then q.other else q.used).origin
  offers b i := (if b then q.other else q.used).information = i
  uses b i := b = false ∧ q.used.information = i
  assurance b _ d p := p ∈ (if b then q.other else q.used).rating.properties d

def Pair.meaning (q : Pair) := UseOfLessTrustedSource q.model false q.used.information

def Rating.below (a b : Rating) (d : Dimension) : Bool :=
  let first := a.properties d
  let second := b.properties d
  first.all second.contains && !(second.all first.contains)

theorem Pair.below_iff (q : Pair) (d : Dimension) :
    q.used.rating.below q.other.rating d = true ↔ q.model.Lower false true q.used.information d := by
  simp [Rating.below, InformationChoice.Lower, InformationChoice.AtMost, Pair.model, List.all_eq_true,
    ← Bool.not_eq_true]

def Pair.test (q : Pair) : Bool :=
  q.used.origin != q.other.origin && q.used.information == q.other.information &&
    [Dimension.verification, .trust, .resistance].any (q.used.rating.below q.other.rating)

theorem Pair.correct (q : Pair) : q.test = true ↔ q.meaning := by
  unfold Pair.test
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.any_eq_true]
  constructor
  · rintro ⟨⟨different, same⟩, d, _, lower⟩
    exact ⟨⟨rfl, rfl⟩, rfl, true, different, same.symm, d, (q.below_iff d).mp lower⟩
  · rintro ⟨_, _, other, different, same, d, lower⟩
    cases other with
    | false => exact (different rfl).elim
    | true =>
      exact ⟨⟨different, same.symm⟩, d, by cases d <;> simp, (q.below_iff d).mpr lower⟩

end CWE.InformationChoice
