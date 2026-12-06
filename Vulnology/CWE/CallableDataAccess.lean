import Vulnology.Theories.Material
import Vulnology.CWE.CallableDataAccessSites
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.CardinalityEvidence
import Vulnology.CWE.CWE1120QuantitativeComplexity

namespace CWE.CallableDataAccess

inductive ClientRole where
  | nonSqlClient | other
  deriving DecidableEq, Lean.FromJson

inductive Grouping where
  | combined | perResource
  deriving DecidableEq, Lean.FromJson

inductive Error where
  | missingInventory | duplicateSite | missingRole | outsideClientScope
  deriving DecidableEq

/-- A successful empty inventory is meaningful. A missing inventory or two
classifications of one written site cannot establish a count. -/
def inventory {Site Key : Type} [DecidableEq Site] (sites : Option (Sites Site Key)) :
    Except Error (List (Resource Key)) := do
  let entries ← CheckedInput.require .missingInventory sites
  if !CardinalityEvidence.uniqueKeys entries then throw .duplicateSite
  return entries.map Prod.snd

def managerCount {Key : Type} (resources : List (Resource Key)) : Nat :=
  resources.countP (fun | .manager _ => true | .file _ => false)

def accessCount {Key : Type} [DecidableEq Key] (grouping : Grouping) (resources : List (Resource Key)) : Nat :=
  match grouping with
  | .combined => resources.length
  | .perResource => resources.foldl (fun highest r => max highest (resources.count r)) 0

def clientMeasure {Site Key : Type} [DecidableEq Site] (role : Option ClientRole)
    (sites : Option (Sites Site Key)) : Except Error Nat :=
  match role with
  | none => .error .missingRole
  | some .other => .error .outsideClientScope
  | some .nonSqlClient => (inventory sites).map managerCount

def resourceMeasure {Site Key : Type} [DecidableEq Site] [DecidableEq Key] (grouping : Grouping)
    (sites : Option (Sites Site Key)) : Except Error Nat :=
  (inventory sites).map (accessCount grouping)

end CWE.CallableDataAccess

namespace CWE

open CallableDataAccess

abbrev ExcessiveNonSqlClientDataAccesses {Site Key : Type} [DecidableEq Site]
    (role : Option ClientRole) (sites : Option (Sites Site Key)) (maximum : Nat) :=
  ExcessiveCodeComplexity (clientMeasure role) (fun actual limit => limit < actual) sites maximum

abbrev ExcessiveFileOrDataAccessOperations {Site Key : Type} [DecidableEq Site] [DecidableEq Key]
    (grouping : Grouping) (sites : Option (Sites Site Key)) (maximum : Nat) :=
  ExcessiveCodeComplexity (resourceMeasure grouping) (fun actual limit => limit < actual) sites maximum

/-- Both rules use the same complete source inventory. Combining all resources
preserves manager excess when the combined limit is at most the client limit. -/
theorem client_excess_implies_combined_access_excess {Site Key : Type} [DecidableEq Site] [DecidableEq Key]
    {sites : Option (Sites Site Key)} {clientLimit combinedLimit : Nat} (limits : combinedLimit ≤ clientLimit)
    (excess : ExcessiveNonSqlClientDataAccesses (some .nonSqlClient) sites clientLimit) :
    ExcessiveFileOrDataAccessOperations .combined sites combinedLimit := by
  obtain ⟨n, measured, over⟩ := excess
  cases h : inventory sites with
  | error e => simp [clientMeasure, h, Except.map, Except.toOption] at measured
  | ok rs =>
    have eq : managerCount rs = n := by
      simpa [clientMeasure, h, Except.map, Except.toOption] using measured
    refine ⟨rs.length, ?_, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt limits over) ?_⟩
    · simp [resourceMeasure, h, Except.map, Except.toOption, accessCount]
    · rw [← eq]
      exact List.countP_le_length

end CWE
