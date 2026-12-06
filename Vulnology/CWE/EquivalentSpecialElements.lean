import Vulnology.CWE.ControlElementFilter

namespace CWE

/-- The baseline role is the control meaning of each spelling before the same
product's processing. None denotes a spelling without a control role in this
context. Acceptability is the reviewed postcondition for that occurrence. -/
structure EquivalentElements (Input Wire Meaning Element Context Role : Type) where
  filter : ControlElementFilter Input Wire Meaning Element
  context : Input → Context
  baseline : Input → Element → Option Role
  acceptable : Input → Element → Wire → Prop

namespace EquivalentElements
variable {I W M E K R : Type} (m : EquivalentElements I W M E K R)

def produced (x : I × E) (test : W → Prop) : Prop :=
  m.filter.elements.flow.inScope x.1 ∧ m.filter.elements.received x.1 ∧
  ∃ w, m.filter.elements.flow.produced x.1 w ∧ test w

def handled (x : I × E) : Prop := m.produced x fun w =>
  m.acceptable x.1 x.2 w ∧ ¬ m.filter.canControl x.1 x.2 w

def missed (x : I × E) : Prop := m.produced x fun w =>
  ¬ m.acceptable x.1 x.2 w ∧ m.filter.canControl x.1 x.2 w

end EquivalentElements

variable {I W M E K R : Type}

/-- Exchange of the two observations leaves the verdict unchanged. Both
representations must have the same actual *control* meaning in one context. -/
def ImproperNeutralizationOfEquivalentSpecialElements (m : EquivalentElements I W M E K R)
    (a b : I × E) : Prop :=
  a.2 ≠ b.2 ∧ m.context a.1 = m.context b.1 ∧ (m.baseline a.1 a.2).isSome = true ∧
  m.baseline a.1 a.2 = m.baseline b.1 b.2 ∧
  ((m.handled a ∧ m.missed b) ∨ (m.handled b ∧ m.missed a))

theorem EquivalentElements.swap {m : EquivalentElements I W M E K R} {a b}
    (bad : ImproperNeutralizationOfEquivalentSpecialElements m a b) :
    ImproperNeutralizationOfEquivalentSpecialElements m b a := by
  obtain ⟨different, context, active, equivalent, either⟩ := bad
  exact ⟨Ne.symm different, context.symm, equivalent ▸ active, equivalent.symm, either.symm⟩

theorem EquivalentElements.distinct_contexts {m : EquivalentElements I W M E K R} {a b}
    (apart : m.context a.1 ≠ m.context b.1) : ¬ ImproperNeutralizationOfEquivalentSpecialElements m a b :=
  fun h => apart h.2.1

theorem EquivalentElements.missed_to_75 {m : EquivalentElements I W M E K R} {x : I × E}
    (residual : m.missed x) (supplied : m.filter.contributes x.1 x.2) (data : m.filter.dataOnly x.1 x.2) :
    FailureToSanitizeIntoDataPlane m.filter x.1 := by
  obtain ⟨scope,received,w,produced,_,control⟩ := residual
  exact ⟨scope,received,x.2,w,supplied,data,produced,control⟩

theorem EquivalentElements.to_75 {m : EquivalentElements I W M E K R} {a b}
    (bad : ImproperNeutralizationOfEquivalentSpecialElements m a b)
    (sourceA : m.filter.contributes a.1 a.2) (dataA : m.filter.dataOnly a.1 a.2)
    (sourceB : m.filter.contributes b.1 b.2) (dataB : m.filter.dataOnly b.1 b.2) :
    FailureToSanitizeIntoDataPlane m.filter a.1 ∨ FailureToSanitizeIntoDataPlane m.filter b.1 := by
  rcases bad.2.2.2.2 with h | h
  · exact Or.inr (m.missed_to_75 h.2 sourceB dataB)
  · exact Or.inl (m.missed_to_75 h.2 sourceA dataA)

end CWE
