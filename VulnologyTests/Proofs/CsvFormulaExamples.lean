import VulnologyExamples.CsvFormulaExamples

namespace VulnologyTests.Proofs.CsvFormulaExamples

theorem case_1236_unintended_formula : (
open CWE CWE.CSVFormulaExport CWE.CSVFormulaExport.Examples in ImproperNeutralizationOfFormulaElementsInCSV raw.model ()
) :=
CWE.CSVFormulaExport.Examples.unintended

theorem case_1236_authorized_arithmetic : (
open CWE CWE.CSVFormulaExport CWE.CSVFormulaExport.Examples in ¬ ImproperNeutralizationOfFormulaElementsInCSV {raw with allowsFormula := true}.model ()
) :=
CWE.CSVFormulaExport.Examples.permitted

theorem case_1236_non_user_content : (
open CWE CWE.CSVFormulaExport CWE.CSVFormulaExport.Examples in ¬ ImproperNeutralizationOfFormulaElementsInCSV {raw with userProvided := false}.model ()
) :=
CWE.CSVFormulaExport.Examples.independent

theorem case_1236_number_is_data : (
open CWE CWE.CSVFormulaExport CWE.CSVFormulaExport.Examples in ¬ ImproperNeutralizationOfFormulaElementsInCSV {raw with kind := .number}.model ()
) :=
CWE.CSVFormulaExport.Examples.numeric

theorem case_1236_74_does_not_locate_formula : (
open CWE CWE.CSVFormulaExport CWE.CSVFormulaExport.Examples in DownstreamInjection adjacent.model.elements () ∧ ¬ ImproperNeutralizationOfFormulaElementsInCSV adjacent.model ()
) :=
CWE.CSVFormulaExport.Examples.downstream_without_csv

end VulnologyTests.Proofs.CsvFormulaExamples
