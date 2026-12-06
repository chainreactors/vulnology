import Vulnology.CWE.CsvFormula

namespace CWE.CSVFormulaExport

inductive Kind where
  | text | number | formula
  deriving DecidableEq

/-- One decoded contributor cell and one observed spreadsheet interpretation.
Coordinates may differ, for example when a neighboring cell is a formula. -/
structure Observation where
  wire : String
  storedCell : Nat
  interpretedCell : Nat
  kind : Kind
  userProvided : Bool
  allowsFormula : Bool

def Observation.model (e : Observation) : CSVFormulaExport Unit String Kind Nat where
  elements := {
    flow := {
      inScope _ := True
      produced _ w := w = e.wire
      interpret w outcome := w = e.wire ∧ outcome = some e.kind
      acceptable _ k := k ≠ .formula ∨ e.allowsFormula = true }
    received _ := True
    externallyInfluenced _ := e.userProvided = true
    constructed _ := True
    special _ _ := e.kind = .formula
    intended _ outcome := outcome ≠ some .formula ∨ e.allowsFormula = true }
  userProvided _ := e.userProvided = true
  saved _ w := w = e.wire
  stores _ w c := w = e.wire ∧ c = e.storedCell
  formula w k c := w = e.wire ∧ k = .formula ∧ c = e.interpretedCell

theorem Observation.characterization (e : Observation) :
    ImproperNeutralizationOfFormulaElementsInCSV e.model () ↔
      e.userProvided = true ∧ e.kind = .formula ∧ e.allowsFormula = false ∧ e.storedCell = e.interpretedCell := by
  constructor
  · rintro ⟨_, _, _, _, _, _, ⟨rfl, kind, ⟨_, rfl⟩, unintended⟩, _, _, _, _, eq, ⟨_, rfl⟩, _, _, same⟩
    exact ⟨‹e.userProvided = true›, kind, Bool.eq_false_iff.mpr (fun allowed => unintended (Or.inr allowed)), same⟩
  · rintro ⟨origin, kind, policy, same⟩
    refine ⟨trivial, trivial, origin, trivial, e.wire, some e.kind, ⟨rfl, kind, ⟨rfl,rfl⟩, ?_⟩,
      origin, rfl, e.kind, e.storedCell, rfl, ⟨rfl,rfl⟩, rfl, kind, same⟩
    simp [Observation.model, kind, policy]

instance (e : Observation) : Decidable (ImproperNeutralizationOfFormulaElementsInCSV e.model ()) :=
  decidable_of_iff _ e.characterization.symm

end CWE.CSVFormulaExport
