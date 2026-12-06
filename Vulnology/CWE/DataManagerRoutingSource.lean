import Vulnology.Theories.Material
import Vulnology.CWE.DataManagerRouting
import Vulnology.CWE.CallableDataAccessReport

namespace CWE.DataManagerRouting.Source

open CallableDataAccess (Resource Sites)
abbrev Report := CallableDataAccess.Source.Report

structure Approval where
  scope : SourcePolicy.Scope
  reportSha256 : String
  expected : Option Nat
  dedicated : Option Bool
  governed : List (Nat × Bool)
  deriving Lean.FromJson

/-- A native observer saw this manager handle receive the call at this source
site. Component IDs identify deployed instances, independently of API names. -/
structure UseReceipt where
  site : Nat
  binding : Nat
  component : Nat
  deriving Lean.FromJson

structure Environment where
  scope : SourcePolicy.Scope
  entryManagers : Option (List Nat)
  managerBindings : List (Nat × Nat)
  uses : List UseReceipt
  deriving Lean.FromJson

inductive Failure where
  | source (reason : SourceOperands.Error)
  | missingApproval | wrongApprovalScope | wrongReport | wrongEnvironmentScope | missingExpected
  | foreignSitePolicy (site : Nat) | missingSitePolicy (site : Nat) | ambiguousSitePolicy (site : Nat) | missingEntryPath
  | unknownManager (binding : Nat) | ambiguousManager (binding : Nat)
  | unknownUseSite (site : Nat) | ambiguousUseSite (site : Nat) | notManagerUse (site : Nat)
  | differentHandle (site : Nat) | differentComponent (site : Nat)
  | deployment (reason : Error)
  deriving DecidableEq

private def Environment.manager (e : Environment) (binding : Nat) : Except Failure Nat :=
  CheckedInput.lookupUnique (.unknownManager binding) (.ambiguousManager binding) binding e.managerBindings

private def UseReceipt.read (receipt : UseReceipt) (sites : Sites Nat Nat) (e : Environment) : Except Failure Nat := do
  let r ← CheckedInput.lookupUnique (.unknownUseSite receipt.site) (.ambiguousUseSite receipt.site) receipt.site sites
  let .manager binding := r | throw (.notManagerUse receipt.site)
  if binding != receipt.binding then throw (.differentHandle receipt.site)
  let component ← e.manager binding
  if component != receipt.component then throw (.differentComponent receipt.site)
  return component

private def governedPaths (sites : Sites Nat Nat) (a : Approval) (e : Environment) :
    Except Failure (List (Nat × List Nat)) := do
  if let some (site, _) := a.governed.find? (fun row => !sites.any (fun access => access.1 == row.1)) then
    throw (.foreignSitePolicy site)
  let mut paths := []
  for (site, receiver) in sites do
    let governed ← CheckedInput.lookupUnique (.missingSitePolicy site) (.ambiguousSitePolicy site) site a.governed
    if governed then
      let entry ← CheckedInput.require .missingEntryPath e.entryManagers
      let path ← match receiver with
        | .manager binding => do pure (entry ++ [← e.manager binding])
        | .file _ => pure entry
      paths := (site, path) :: paths
  return paths.reverse

def inspect (report : Report) (scope : SourcePolicy.Scope) (source digest : String)
    (approval : Option Approval) (env : Environment) : Except Failure (Evidence Nat Nat) := do
  let sites ← (report.read scope source).mapError Failure.source
  let a ← CheckedInput.require .missingApproval approval
  if a.scope != scope then throw .wrongApprovalScope
  if a.reportSha256 != digest then throw .wrongReport
  if env.scope != scope then throw .wrongEnvironmentScope
  let expected ← CheckedInput.require .missingExpected a.expected
  let paths ← governedPaths sites a env
  let used ← env.uses.mapM (fun receipt => receipt.read sites env)
  return ⟨⟨expected, paths⟩, a.dedicated, used⟩

def assess (report : Report) (scope : SourcePolicy.Scope) (source digest : String)
    (approval : Option Approval) (env : Environment) (rule : Rule) : Except Failure Bool := do
  let evidence ← inspect report scope source digest approval env
  (evidence.assess rule).mapError Failure.deployment

/-- Recover both the exact source evidence and the meaning of either
successful verdict on every deployment consistent with that evidence. -/
theorem assessed (report scope source digest approval env rule) {b : Bool}
    (actual : assess report scope source digest approval env rule = .ok b) :
    ∃ e, inspect report scope source digest approval env = .ok e ∧
      ∀ d, e.Compatible d → (b = true ↔ rule.meaning e.routes d) := by
  cases h : inspect report scope source digest approval env with
  | error reason => simp [assess, h, Bind.bind, Except.bind] at actual
  | ok e =>
    refine ⟨e, rfl, fun d compatible => e.assessed_iff d compatible ?_⟩
    cases decision : e.assess rule with
    | error reason => simp [assess, h, Bind.bind, Except.bind, decision, Except.mapError] at actual
    | ok v => simpa [assess, h, Bind.bind, Except.bind, decision, Except.mapError] using actual

end CWE.DataManagerRouting.Source
