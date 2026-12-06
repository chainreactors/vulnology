import Vulnology.CWE.CsvFormulaCell

namespace CWE.CSVFormulaExport.Examples

def raw : Observation := ⟨"saved row", 1, 1, .formula, true, false⟩

theorem unintended : ImproperNeutralizationOfFormulaElementsInCSV raw.model () := by decide

theorem permitted : ¬ ImproperNeutralizationOfFormulaElementsInCSV {raw with allowsFormula := true}.model () := by decide

theorem independent : ¬ ImproperNeutralizationOfFormulaElementsInCSV {raw with userProvided := false}.model () := by decide

theorem numeric : ¬ ImproperNeutralizationOfFormulaElementsInCSV {raw with kind := .number}.model () := by decide

def adjacent := {raw with interpretedCell := 0}

theorem downstream_without_csv : DownstreamInjection adjacent.model.elements () ∧
    ¬ ImproperNeutralizationOfFormulaElementsInCSV adjacent.model () := by
  constructor
  · exact ⟨⟨trivial, trivial, adjacent.wire, some .formula,
      rfl, rfl, ⟨rfl,rfl⟩, by simp [adjacent,raw,Observation.model]⟩, rfl, trivial⟩
  · decide

end CWE.CSVFormulaExport.Examples
