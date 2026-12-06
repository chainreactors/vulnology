import Vulnology.CWE.SpecialElementModel

namespace CWE

/-- Export and import share one CSV representation and cell coordinate. The
downstream interpretation may be established for a supported reader without
requiring a further effect of calculating the expression. -/
structure CSVFormulaExport (Input Wire Meaning Cell : Type) where
  elements : SpecialElementFlow Input Wire Meaning
  userProvided : Input → Prop
  saved : Input → Wire → Prop
  stores : Input → Wire → Cell → Prop
  formula : Wire → Meaning → Cell → Prop

variable {I W M C : Type}

def CSVFormulaExport.context (m : CSVFormulaExport I W M C) (i : I) (w : W) (outcome : Option M) : Prop :=
  m.userProvided i ∧ m.saved i w ∧ ∃ meaning cell, outcome = some meaning ∧
    m.stores i w cell ∧ m.formula w meaning cell

def ImproperNeutralizationOfFormulaElementsInCSV (m : CSVFormulaExport I W M C) (i : I) : Prop :=
  InjectionInContext m.elements m.context i

theorem CSVFormulaExport.to_downstream {m : CSVFormulaExport I W M C} {i}
    (h : ImproperNeutralizationOfFormulaElementsInCSV m i) : DownstreamInjection m.elements i :=
  injectionInContext_implies_downstreamInjection h

theorem CSVFormulaExport.no_open_formula {m : CSVFormulaExport I W M C} {i}
    (separate : ∀ w meaning cell, m.stores i w cell → ¬ m.formula w meaning cell) :
    ¬ ImproperNeutralizationOfFormulaElementsInCSV m i := by
  rintro ⟨_, _, _, _, w, _, _, _, _, meaning, cell, _, stored, typed⟩
  exact separate w meaning cell stored typed

end CWE
