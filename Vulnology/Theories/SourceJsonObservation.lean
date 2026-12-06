import Vulnology.Theories.Material

namespace SourceJson

/-- The outer option records whether the reader observed this field. An
explicit null is an observation. A malformed object or value is a decode error. -/
def observedField {α : Type} [Lean.FromJson α] (json : Lean.Json) (key : String) :
    Except String (Option (Option α)) := do
  let fields ← json.getObj?
  (fields.find compare key).mapM Lean.fromJson?

end SourceJson
