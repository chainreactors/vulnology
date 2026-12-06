import Vulnology.Theories.Material
import Vulnology.CWE.PasswordHashEffort
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.NaturalThreshold

namespace CWE.PasswordHashWork.Source

open PythonSource.FunctionReceipt

structure Sites where
  imported : Nat
  guard : Nat
  derived : Nat
  skipped : Nat
  deriving Lean.FromJson

structure Receipt extends Header where
  sites : Sites
  enroll : Bool
  rounds : Nat
  saltBytes : Nat
  resultBytes : Nat
  trace : List Nat
  deriving Lean.FromJson

structure Review extends Approval where
  password : Option Bool
  record : String
  environment : String
  unit : String
  minWork : Option Nat
  calibrationRevision : String
  deriving Lean.FromJson

/-- Bounds refer to the entire offline test in the named environment. The
upper bound describes an available test; the lower bound covers all tests. -/
structure Calibration where
  edition : String
  record : String
  environment : String
  unit : String
  algorithm : String
  rounds : Nat
  saltBytes : Nat
  keyBytes : Nat
  availableUpper : Option Nat
  universalLower : Option Nat
  deriving Lean.FromJson

structure Input where
  receipt : Receipt
  calibration : Calibration
  calibrationRevision : String

inductive Error where
  | header (cause : PythonSource.FunctionReceipt.Error) | invalidSource | differentExecution
  | unknownPurpose | unknownPolicy | differentCalibration | differentScheme | inconsistentBounds | unresolvedEffort
  deriving DecidableEq

def Receipt.checkExecution (r : Receipt) (source : String) : Except Error Unit := do
  let [v, salt, rounds, selected] := r.parameters | throw .invalidSource
  if r.parameters.contains "pbkdf2_hmac" then throw .invalidSource
  let decl := "def " ++ r.entry ++ "(" ++ String.intercalate ", " r.parameters ++ "):\n    "
  let guard := decl ++ "from hashlib import pbkdf2_hmac\n    "
  let call := guard ++ "if " ++ selected ++ ":\n        "
  let skipped := call ++ "return pbkdf2_hmac(\"sha256\", " ++ v ++ ", " ++ salt ++ ", " ++ rounds ++ ", dklen=32)\n    "
  let s := r.sites
  if source != skipped ++ "return b\"\"\n" || s.imported != decl.utf8ByteSize || s.imported != r.bodySite ||
      s.guard != guard.utf8ByteSize || s.derived != call.utf8ByteSize || s.skipped != skipped.utf8ByteSize then
    throw .invalidSource
  if r.rounds == 0 || r.rounds > 1000000 || r.saltBytes != 16 ||
      r.trace != [s.imported, s.guard, if r.enroll then s.derived else s.skipped] ||
      r.resultBytes != (if r.enroll then 32 else 0) then throw .differentExecution

private def Calibration.classify (c : Calibration) (minimum : Nat) : Except Error Finding := do
  let bound ← (NaturalThreshold.classify minimum c.universalLower c.availableUpper).mapError fun
    | .reversed => .inconsistentBounds
    | .missingLower | .missingUpper | .overlap => .unresolvedEffort
  match bound with
  | .below upper short => return .cheap upper minimum short
  | .enough lower meets => return .sufficient lower minimum meets

def rule : SourceInspection.Rule Input Review Error Finding where
  inspect input source sr rr a := do
    let r := input.receipt
    (r.toHeader.check "witness-python-password-work/1" source sr rr a.toApproval).mapError Error.header
    r.checkExecution source
    if !r.enroll then return .noGeneration
    if !(← CheckedInput.require .unknownPurpose a.password) then return .otherInput
    let minimum ← CheckedInput.require .unknownPolicy a.minWork
    if [a.environment, a.unit, a.record].any (fun s => s.toList.all Char.isWhitespace) then
      throw .unknownPolicy
    let c := input.calibration
    if !SourceDigest.isSha256 input.calibrationRevision || input.calibrationRevision != a.calibrationRevision ||
        c.edition.toList.all Char.isWhitespace || (c.environment, c.unit, c.record) != (a.environment, a.unit, a.record) then
      throw .differentCalibration
    if c.algorithm != "PBKDF2-HMAC-SHA256" || c.rounds != r.rounds ||
        c.saltBytes != r.saltBytes || c.keyBytes != r.resultBytes then throw .differentScheme
    c.classify minimum
  meaning f := f.indicates = true
  decideMeaning _ := inferInstance

end CWE.PasswordHashWork.Source
