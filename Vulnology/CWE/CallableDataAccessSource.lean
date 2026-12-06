import Vulnology.Theories.Material
import Vulnology.CWE.CallableDataAccess
import Vulnology.CWE.CallableDataAccessReport

namespace CWE.CallableDataAccess.Source

/-- For a per-resource policy the host identifies the logical resource for
each used handle. Two input parameters may designate the same resource. -/
structure Approval where
  scope : SourcePolicy.Scope
  reportSha256 : String
  clientRole : Option ClientRole
  clientMaximum : Option Nat
  grouping : Option Grouping
  resourceMaximum : Option Nat
  resourceKeys : List (Nat × Nat)
  deriving Lean.FromJson

inductive Rule where
  | client | resources
  deriving DecidableEq

inductive Failure where
  | source (reason : SourceOperands.Error)
  | missingApproval | wrongApprovalScope | differentReport | missingMaximum | missingGrouping
  | missingResource (parameter : Nat) | ambiguousResource (parameter : Nat)
  | measurement (reason : Error)
  deriving DecidableEq

private def rekey (keys : List (Nat × Nat)) (r : Resource Nat) : Except Failure (Resource Nat) :=
  let key site := CheckedInput.lookupUnique (.missingResource site) (.ambiguousResource site) site keys
  match r with
  | .manager site => (key site).map Resource.manager
  | .file site => (key site).map Resource.file

inductive Constraint where
  | client (role : Option ClientRole)
  | resources (grouping : Grouping)

structure Assessment where
  sites : Sites Nat Nat
  constraint : Constraint
  maximum : Nat

def inspect (r : Report) (scope : SourcePolicy.Scope) (source digest : String) (approval : Option Approval)
    (rule : Rule) : Except Failure Assessment := do
  let sites ← (r.read scope source).mapError Failure.source
  let a ← CheckedInput.require .missingApproval approval
  if a.scope != scope then throw .wrongApprovalScope
  if a.reportSha256 != digest then throw .differentReport
  match rule with
  | .client =>
    return ⟨sites, .client a.clientRole, ← CheckedInput.require .missingMaximum a.clientMaximum⟩
  | .resources =>
    let grouping ← CheckedInput.require .missingGrouping a.grouping
    let maximum ← CheckedInput.require .missingMaximum a.resourceMaximum
    let resolved ← match grouping with
      | .combined => pure sites
      | .perResource => sites.mapM fun (site, r) => do return (site, ← rekey a.resourceKeys r)
    return ⟨resolved, .resources grouping, maximum⟩

def Assessment.measure (a : Assessment) : Except Error Nat :=
  match a.constraint with
  | .client role => clientMeasure role (some a.sites)
  | .resources g => resourceMeasure g (some a.sites)

def Assessment.Exceeds (a : Assessment) : Prop :=
  match a.constraint with
  | .client role => ExcessiveNonSqlClientDataAccesses role (some a.sites) a.maximum
  | .resources g => ExcessiveFileOrDataAccessOperations g (some a.sites) a.maximum

theorem Assessment.exceeds_iff (a : Assessment) :
    a.Exceeds ↔ ∃ n ∈ a.measure.toOption, a.maximum < n := by
  cases a with | mk sites constraint maximum => cases constraint <;> rfl

def Assessment.verdict (a : Assessment) : Except Failure Bool :=
  (a.measure.map (fun n => decide (a.maximum < n))).mapError Failure.measurement

theorem Assessment.verdict_iff (a : Assessment) (b : Bool) :
    a.verdict = .ok b ↔ ∃ n ∈ a.measure.toOption, decide (a.maximum < n) = b := by
  cases h : a.measure <;> simp [Assessment.verdict, h, Except.map, Except.mapError, Except.toOption]

theorem Assessment.positive_iff (a : Assessment) : a.verdict = .ok true ↔ a.Exceeds := by
  rw [a.verdict_iff, a.exceeds_iff]
  simp

theorem Assessment.negative_iff (a : Assessment) :
    a.verdict = .ok false ↔ a.measure.toOption.isSome ∧ ¬ a.Exceeds := by
  rw [a.verdict_iff, a.exceeds_iff]
  cases a.measure <;> simp [Except.toOption]

def assess (r : Report) (scope : SourcePolicy.Scope) (source digest : String) (approval : Option Approval) (rule : Rule) :=
  (inspect r scope source digest approval rule).bind Assessment.verdict

theorem positive_iff (r scope source digest approval rule) :
    assess r scope source digest approval rule = .ok true ↔
      ∃ a, inspect r scope source digest approval rule = .ok a ∧ a.Exceeds := by
  cases h : inspect r scope source digest approval rule <;> simp [assess, h, Except.bind, Assessment.positive_iff]

theorem negative_iff (r scope source digest approval rule) :
    assess r scope source digest approval rule = .ok false ↔
      ∃ a, inspect r scope source digest approval rule = .ok a ∧ a.measure.toOption.isSome ∧ ¬ a.Exceeds := by
  cases h : inspect r scope source digest approval rule <;> simp [assess, h, Except.bind, Assessment.negative_iff]

end CWE.CallableDataAccess.Source
