import Vulnology.Theories.Material

namespace CWE

namespace InformationChoice

inductive Dimension where | verification | trust | resistance
  deriving DecidableEq, Lean.FromJson

end InformationChoice

/-- Bindings in one use context identify available sources and information.
Assurance properties belong to each binding for the given information and
dimension. Strict inclusion induces a partial order on assurance sets. -/
structure InformationChoice (Binding Origin Information Property : Type) where
  origin : Binding → Origin
  offers : Binding → Information → Prop
  uses : Binding → Information → Prop
  assurance : Binding → Information → InformationChoice.Dimension → Property → Prop

namespace InformationChoice

def AtMost (m : InformationChoice B O I P) (a b : B) (i : I) (d : Dimension) : Prop :=
  ∀ p, m.assurance a i d p → m.assurance b i d p

def Lower (m : InformationChoice B O I P) (a b : B) (i : I) (d : Dimension) : Prop :=
  m.AtMost a b i d ∧ ¬ m.AtMost b a i d

theorem lower_transitive {m : InformationChoice B O I P} {a b c i d}
    (ab : m.Lower a b i d) (bc : m.Lower b c i d) : m.Lower a c i d :=
  ⟨fun p x => bc.1 p (ab.1 p x), fun ca => bc.2 (fun p x => ab.1 p (ca p x))⟩

theorem incomparable {m : InformationChoice B O I P} {a b i d}
    (ab : ¬ m.AtMost a b i d) (ba : ¬ m.AtMost b a i d) :
    ¬ m.Lower a b i d ∧ ¬ m.Lower b a i d := ⟨fun h => ab h.1, fun h => ba h.1⟩

end InformationChoice

def UseOfLessTrustedSource (m : InformationChoice B O I P) (used : B) (i : I) : Prop :=
  m.uses used i ∧ m.offers used i ∧ ∃ other, m.origin used ≠ m.origin other ∧ m.offers other i ∧
    ∃ d, m.Lower used other i d

theorem unused_excludes_less_trusted {m : InformationChoice B O I P} {b i} (unused : ¬ m.uses b i) :
    ¬ UseOfLessTrustedSource m b i := fun h => unused h.1

theorem no_alternative_excludes_less_trusted {m : InformationChoice B O I P} {b i}
    (only : ∀ other, m.offers other i → m.origin other = m.origin b) :
    ¬ UseOfLessTrustedSource m b i := by
  rintro ⟨_, _, other, different, available, _⟩
  exact different (only other available).symm

end CWE
