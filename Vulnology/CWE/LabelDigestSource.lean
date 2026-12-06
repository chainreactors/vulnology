import Vulnology.Theories.Material
import Vulnology.CWE.DigestStrength
import Vulnology.Theories.PythonHashlibDigest
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.CheckedAssessment

namespace CWE.DigestStrength.Python

open PythonSource.FunctionReceipt

export PythonSource.HashlibDigest (Algorithm Trial Report)

structure Context where
  scenario : String
  workUnit : String
  chancePermille : Nat
  deriving DecidableEq, Lean.FromJson

structure Review extends Approval where
  expected : Option (List HashProperty)
  context : Option Context
  budget : Option Nat
  studyRevision : Option String
  deriving Lean.FromJson

structure Study where
  reference : String
  assumptions : String
  algorithm : Algorithm
  hexChars : Nat
  context : Context
  estimates : List Estimate
  deriving Lean.FromJson

inductive Error where
  | header (why : PythonSource.FunctionReceipt.Error) | wrongProvider | differentBody | invalidWidth | wrongReturn
  | unknownExpectations | duplicateExpectation | unknownContext | unknownBudget | unreviewedStudy
  | wrongStudy | differentScheme | differentContext | duplicateEstimate | invalidBounds
  | missingEstimate (p : HashProperty) | indeterminate
  deriving DecidableEq

inductive Observation where | ordinary | reviewed (result : Decision)

private def ordinaryUse : HashSecurity Unit Unit Empty :=
  ⟨fun _ _ => True, fun _ _ => False, fun _ _ => False, fun _ _ _ _ => False⟩

def Observation.violation : Observation → Prop
  | .ordinary => UseOfWeakHash ordinaryUse () ()
  | .reviewed d => d.violation

def Observation.test : Observation → Bool | .ordinary => false | .reviewed d => d.test

theorem Observation.correct (o : Observation) : o.test = true ↔ o.violation := by
  cases o with
  | ordinary => simp [test, violation, UseOfWeakHash, ordinaryUse]
  | reviewed d => exact Evidence.correct d.toEvidence

private def Error.observation : PythonSource.HashlibDigest.Error → Error
  | .header why => .header why
  | .wrongProvider => .wrongProvider
  | .differentBody => .differentBody
  | .invalidWidth => .invalidWidth
  | .wrongReturn => .wrongReturn

private def named (s : String) := !(s.toList.all Char.isWhitespace)

def inspect (r : Report) (src sr rr : String) (a : Review) (studyRevision : String) (study : Study) :
    Except Error Observation := do
  let width ← (r.observe src sr rr a.toApproval).mapError Error.observation
  let expected ← CheckedInput.require .unknownExpectations a.expected
  if !expected.Nodup then throw .duplicateExpectation
  if expected.isEmpty then return .ordinary
  let context ← CheckedInput.require .unknownContext a.context
  let budget ← CheckedInput.require .unknownBudget a.budget
  let approved ← CheckedInput.require .unreviewedStudy a.studyRevision
  if !SourceDigest.isSha256 studyRevision || approved != studyRevision ||
      !named study.reference || !named study.assumptions then throw .wrongStudy
  if r.algorithm != study.algorithm || width != study.hexChars then throw .differentScheme
  if context != study.context || !named context.scenario || !named context.workUnit ||
      context.chancePermille == 0 || context.chancePermille > 1000 then throw .differentContext
  if !(study.estimates.map Estimate.property).Nodup then throw .duplicateEstimate
  if !study.estimates.all (fun row => row.lower ≤ row.upper) then throw .invalidBounds
  let e : Evidence := ⟨expected, budget, study.estimates⟩
  if h : e.test = true ∨ e.excluded = true then return .reviewed ⟨e, h⟩
  if let some p := expected.find? (fun p => !study.estimates.any (fun row => row.property == p)) then
    throw (.missingEstimate p)
  throw .indeterminate

def assess (r src sr rr a revision study) := (inspect r src sr rr a revision study).map Observation.test

theorem positive_iff (r src sr rr a revision study) : assess r src sr rr a revision study = .ok true ↔
    ∃ o, inspect r src sr rr a revision study = .ok o ∧ o.violation :=
  CheckedAssessment.positive_iff _ _ _ Observation.correct

theorem negative_iff (r src sr rr a revision study) : assess r src sr rr a revision study = .ok false ↔
    ∃ o, inspect r src sr rr a revision study = .ok o ∧ ¬ o.violation :=
  CheckedAssessment.negative_iff _ _ _ Observation.correct

theorem error_iff (r src sr rr a revision study why) : assess r src sr rr a revision study = .error why ↔
    inspect r src sr rr a revision study = .error why := CheckedAssessment.error_iff _ _ _

end CWE.DigestStrength.Python
