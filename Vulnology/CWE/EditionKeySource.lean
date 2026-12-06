import Vulnology.Theories.Material
import Vulnology.CWE.SqlKeyAccess
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceInspectionRule

namespace CWE.SqlKey.Edition
open PythonSource.FunctionReceipt

structure Row where
  key : Nat
  owner : String
  label : String
  deriving Lean.FromJson, BEq

structure Column where
  column : String
  position : Nat
  deriving Lean.FromJson, BEq

structure Trial where
  account : String
  number : Nat
  expanded : List String
  rows : List Row
  deriving Lean.FromJson

structure Report extends Header where
  engine : String
  driver : String
  table : String
  primary : List Column
  inventory : List Row
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  engine : String
  driver : String
  actor : String
  original : Nat
  replacement : Nat
  controlled : Option (List Nat)
  entitled : Option (List Nat)
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | source | engine | primary | inventory
  | statement | rows | actor | missingControl | missingPolicy | domain | unknownTrial
  deriving DecidableEq

private def accounts := ["studio","gallery"]
private def numbers := [1,2,3]
private def records : List Row := [⟨1,"studio","ochre"⟩,⟨2,"gallery","slate"⟩]
private def query := "SELECT id, owner, label FROM edition WHERE id = ? AND owner = ?"

private def Trial.validate (t : Trial) (inventory : List Row) : Except Error Unit := do
  if t.expanded != ["SELECT id, owner, label FROM edition WHERE id = " ++ toString t.number ++
      " AND owner = '" ++ t.account ++ "'"] then throw .statement
  if t.rows != inventory.filter (fun row => row.key == t.number && row.owner == t.account) then throw .rows

structure Evidence where
  trial : Trial
  inventory : List Row
  original : Nat
  controlled : List Nat
  entitled : List Nat

private def Evidence.selects (e : Evidence) (key row : Nat) : Prop :=
  key = row ∧ (e.inventory.map Row.key).contains row = true

def Evidence.statement (e : Evidence) : Statement String Nat Nat where
  access := {
    actor := e.trial.account, inScope := True, original := e.original, replacement := e.trial.number,
    canModify := fun k j => k ∈ e.controlled ∧ j ∈ e.controlled,
    selects := e.selects,
    belongsTo := fun row who => e.inventory.any (fun r => r.key == row && r.owner == who) = true,
    entitled := fun row => row ∈ e.entitled,
    accessible := fun k row => k = e.trial.number ∧ (e.trial.rows.map Row.key).contains row = true }
  primary := e.selects
  bound k := k = e.trial.number
  inTable row := (e.inventory.map Row.key).contains row = true

def Evidence.meaning (e : Evidence) := UserControlledSqlPrimaryKey e.statement e.trial.number

theorem Evidence.decision (e : Evidence) : e.meaning ↔
    e.original ≠ e.trial.number ∧ e.original ∈ e.controlled ∧ e.trial.number ∈ e.controlled ∧
    e.trial.number ∈ e.inventory.map Row.key ∧ e.trial.number ∉ e.entitled ∧
    e.trial.number ∈ e.trial.rows.map Row.key := by
  simp [meaning, UserControlledSqlPrimaryKey, Statement.candidate, statement, selects, and_assoc]

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect r src sr rr a := do
    (r.toHeader.check "witness-python-edition-key/1" src sr rr a.toApproval).mapError Error.header
    if !r.toHeader.matchesStatements src ["connection","account","number"] [
        (some r.bodySite,"    ","cursor = connection.execute(\"" ++ query ++ "\", (number, account))"),
        (none,"    ","return cursor.fetchall()")] then throw .source
    if r.engine.isEmpty || a.engine != r.engine || !SourceDigest.isSha256 r.driver || a.driver != r.driver then throw .engine
    if r.table != "edition" || r.primary != [⟨"id",1⟩] then throw .primary
    if r.inventory != records ||
        r.trials.map (fun t => (t.account,t.number)) != accounts.flatMap (fun u => numbers.map (fun k => (u,k))) then throw .inventory
    for t in r.trials do t.validate r.inventory
    if !accounts.contains a.actor then throw .actor
    let controlled ← CheckedInput.require .missingControl a.controlled
    let entitled ← CheckedInput.require .missingPolicy a.entitled
    if !controlled.Nodup || !controlled.all numbers.contains || !entitled.Nodup ||
        !entitled.all (r.inventory.map Row.key).contains || !numbers.contains a.original then throw .domain
    let t ← CheckedInput.require .unknownTrial (r.trials.find? (fun t => t.account == a.actor && t.number == a.replacement))
    return ⟨t,r.inventory,a.original,controlled,entitled⟩
  meaning := Evidence.meaning
  decideMeaning e := decidable_of_iff _ e.decision.symm

end CWE.SqlKey.Edition
