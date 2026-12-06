import Vulnology.CWE.CWE1109VariablePurposes

namespace CWE.VariablePurposes

variable {Element Binding TaskId Datum Gap : Type}

def Includes (a b : VariablePurposes Element Binding TaskId Datum) (el : Element) (v : Binding) : Prop :=
  (∀ task, a.controls el v task → b.controls el v task) ∧
  (∀ datum, a.stores el v datum → b.stores el v datum)

theorem Includes.transfer {a b : VariablePurposes Element Binding TaskId Datum} {el v}
    (included : Includes a b el v) :
    UseOfSameVariableForMultiplePurposes a el v → UseOfSameVariableForMultiplePurposes b el v := by
  rintro (⟨x, y, hx, hy, diff⟩ | ⟨x, y, hx, hy, diff⟩)
  · exact Or.inl ⟨x, y, included.1 _ hx, included.1 _ hy, diff⟩
  · exact Or.inr ⟨x, y, included.2 _ hx, included.2 _ hy, diff⟩

/-- A positive pair survives additional purposes. A negative assessment
requires complete attribution of the selected declaration's uses. -/
structure Assessment (Element Binding TaskId Datum Gap : Type) [DecidableEq TaskId] [DecidableEq Datum] where
  known : Inventory Element Binding TaskId Datum
  gaps : List Gap
  decisive : gaps = [] ∨ known.check = true

variable [DecidableEq TaskId] [DecidableEq Datum]
variable (e : Assessment Element Binding TaskId Datum Gap)

def Assessment.Compatible (m : VariablePurposes Element Binding TaskId Datum) : Prop :=
  Includes e.known.model m e.known.element e.known.binding ∧
  (e.gaps = [] → Includes m e.known.model e.known.element e.known.binding)

theorem Assessment.sound (m : VariablePurposes Element Binding TaskId Datum) (h : e.Compatible m) :
    e.known.check = true ↔ UseOfSameVariableForMultiplePurposes m e.known.element e.known.binding := by
  constructor
  · intro check
    exact h.1.transfer (e.known.correct.mp check)
  · intro actual
    rcases e.decisive with complete | positive
    · exact e.known.correct.mpr ((h.2 complete).transfer actual)
    · exact positive

abbrev Assessment.meaning : Prop :=
  ∀ m, e.Compatible m → UseOfSameVariableForMultiplePurposes m e.known.element e.known.binding

theorem Assessment.known_compatible : e.Compatible e.known.model := by
  have self : Includes e.known.model e.known.model e.known.element e.known.binding := ⟨fun _ => id, fun _ => id⟩
  exact ⟨self, fun _ => self⟩

theorem Assessment.correct : e.known.check = true ↔ e.meaning :=
  ⟨fun yes m h => (e.sound m h).mp yes, fun all => e.known.correct.mpr (all _ e.known_compatible)⟩

theorem Assessment.no_violation_iff : ¬ e.meaning ↔
    ∀ m, e.Compatible m → ¬ UseOfSameVariableForMultiplePurposes m e.known.element e.known.binding := by
  constructor
  · exact fun absent m h actual => absent (e.correct.mp ((e.sound m h).mpr actual))
  · exact fun all positive => all _ e.known_compatible (positive _ e.known_compatible)

end CWE.VariablePurposes
