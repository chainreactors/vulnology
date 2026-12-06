import Vulnology.CWE.CsvFormula

namespace VulnologyTests.Proofs.CsvFormula

theorem case_1236_no_formula_in_stored_cell : (
open CWE CWE.CSVFormulaExport in ∀ {I W M C : Type} {m : CSVFormulaExport I W M C} {i}, (∀ w k c, m.stores i w c → ¬ m.formula w k c) → ¬ ImproperNeutralizationOfFormulaElementsInCSV m i
) :=
@CWE.CSVFormulaExport.no_open_formula

theorem case_1236_to_74 : (
open CWE CWE.CSVFormulaExport in ∀ {I W M C : Type} {m : CSVFormulaExport I W M C} {i}, ImproperNeutralizationOfFormulaElementsInCSV m i → DownstreamInjection m.elements i
) :=
@CWE.CSVFormulaExport.to_downstream

end VulnologyTests.Proofs.CsvFormula
