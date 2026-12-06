import Vulnology.Theories.Material
import Vulnology.CWE.DataInitializerReport
import Vulnology.CWE.CWE1051HardCodedNetworkInitializer
import Vulnology.CWE.CWE1052HardCodedInitializerLiteral
import Vulnology.Theories.CheckedAssessment

namespace CWE.DataInitializerSource

inductive Rule where | network | literal

structure Target where
  site : Nat
  use : Option String

structure ScopedFact where
  use : String
  site : Nat
  value : Bool
  deriving Lean.FromJson

structure Approval where
  reportSha256 : String
  networkRole : Option ScopedFact
  parameterFixed : Option ScopedFact
  deriving Lean.FromJson

inductive FactKind where | networkRole | parameterOrigin
  deriving DecidableEq

inductive Failure where
  | report (reason : Error) | missingApproval | differentReport
  | missingFact (kind : FactKind) | wrongFactSite (kind : FactKind) | wrongFactUse (kind : FactKind)
  deriving DecidableEq

private def readFact (kind : FactKind) (site : Nat) (use : Option String) (provided : Option ScopedFact) :
    Except Failure Bool := do
  let fact ← CheckedInput.require (.missingFact kind) provided
  if fact.site != site then throw (.wrongFactSite kind)
  if fact.use.isEmpty || use != some fact.use then throw (.wrongFactUse kind)
  return fact.value

abbrev Input := InitializerInput Nat Value Nat

def Rule.Evidence : Rule → Type
  | .network => Input × Bool
  | .literal => Input

def Rule.meaning : (r : Rule) → r.Evidence → Prop
  | .network, (i, role) =>
    InitializationWithHardCodedNetworkResourceConfigurationData i (fun site _ => site = i.site ∧ role = true)
  | .literal, i => ExcessiveUseOfHardCodedLiteralsInInitialization i

def Rule.check : (r : Rule) → r.Evidence → Bool
  | .network, (i, role) => i.fixedInCode && role
  | .literal, i => i.fixedInCode && i.form == .literal && !i.simpleInteger && !i.staticConstantElement

theorem Rule.correct (r : Rule) (e : r.Evidence) : r.check e = true ↔ r.meaning e := by
  cases r with
  | network => cases e; simp [check, meaning, InitializationWithHardCodedNetworkResourceConfigurationData]
  | literal => simp [check, meaning, ExcessiveUseOfHardCodedLiteralsInInitialization, and_assoc]

def inspect (rule : Rule) (report : Report) (scope : SourcePolicy.Scope) (source : String)
    (target : Target) (digest : String) (approval : Option Approval) : Except Failure rule.Evidence := do
  let a ← CheckedInput.require .missingApproval approval
  if a.reportSha256 != digest then throw .differentReport
  let observed ← (report.read scope source target.site).mapError Failure.report
  let fixed ← match observed.value with
    | .argument id => readFact .parameterOrigin id target.use a.parameterFixed
    | .integer _ | .boolean _ | .text _ => pure true
  let i := observed.interpret fixed
  match rule with
  | .literal => return i
  | .network => return (i, ← readFact .networkRole i.site target.use a.networkRole)

def assess (r report scope source site digest approval) :=
  (inspect r report scope source site digest approval).map r.check

theorem positive_iff (r report scope source site digest approval) :
    assess r report scope source site digest approval = .ok true ↔
      ∃ e, inspect r report scope source site digest approval = .ok e ∧ r.meaning e :=
  CheckedAssessment.positive_iff _ _ _ r.correct

theorem negative_iff (r report scope source site digest approval) :
    assess r report scope source site digest approval = .ok false ↔
      ∃ e, inspect r report scope source site digest approval = .ok e ∧ ¬ r.meaning e :=
  CheckedAssessment.negative_iff _ _ _ r.correct

theorem error_iff (r report scope source site digest approval reason) :
    assess r report scope source site digest approval = .error reason ↔
      inspect r report scope source site digest approval = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.DataInitializerSource
