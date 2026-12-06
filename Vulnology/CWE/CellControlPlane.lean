import Vulnology.CWE.ControlElementFilter
import Vulnology.CWE.CsvCellSource

namespace CWE.CSVFormulaExport.Observation

/-- The two admitted writers carry the contributor's supplied field to this
coordinate. Neither constructs arithmetic from product-owned constants. -/
def controlFilter (e : Observation) : ControlElementFilter Unit String Kind Nat where
  elements := e.model.elements
  contributes _ c := e.userProvided = true ∧ c = e.storedCell
  dataOnly _ _ := e.allowsFormula = false
  canControl _ c w := w = e.wire ∧ c = e.interpretedCell ∧ e.kind = .formula

theorem filter_iff (e : Observation) :
    FailureToSanitizeIntoDataPlane e.controlFilter () ↔
      ImproperNeutralizationOfFormulaElementsInCSV e.model () := by
  rw [e.characterization]
  constructor
  · rintro ⟨_, _, c, _, ⟨origin, rfl⟩, policy, _, _, coord, kind⟩
    exact ⟨origin, kind, policy, coord⟩
  · rintro ⟨origin, kind, policy, coord⟩
    exact ⟨trivial, trivial, e.storedCell, e.wire, ⟨origin, rfl⟩, policy, rfl, rfl, coord, kind⟩

def controlRule : SourceInspection.Rule Source.Receipt Source.Review Source.Error Observation where
  inspect := Source.rule.inspect
  meaning e := FailureToSanitizeIntoDataPlane e.controlFilter ()
  decideMeaning e := decidable_of_iff _ e.filter_iff.symm

end CWE.CSVFormulaExport.Observation
