import Vulnology.CWE.CellControlPlane

namespace VulnologyTests.Proofs.CellControlPlane

theorem case_75_reviewed_cell : (
open CWE CWE.CSVFormulaExport in ∀ e : Observation,
    FailureToSanitizeIntoDataPlane e.controlFilter () ↔ ImproperNeutralizationOfFormulaElementsInCSV e.model ()
) :=
CWE.CSVFormulaExport.Observation.filter_iff

end VulnologyTests.Proofs.CellControlPlane
