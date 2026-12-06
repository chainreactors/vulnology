import Vulnology.Theories.Material
import Vulnology.CWE.HashSalt
import Vulnology.CWE.PasswordWorkSource

namespace CWE.HashSalt.Source

open PythonSource.FunctionReceipt

structure Sites where
  choice : Nat
  call : Nat
  deriving Lean.FromJson

structure Call where
  rounds : Nat
  saltBytes : Nat
  saltDigest : String
  kdfTrace : List Nat
  resultBytes : Nat
  deriving Lean.FromJson

structure Trial where
  «public» : Bool
  enroll : Bool
  trace : List Nat
  calls : List Call
  deriving Lean.FromJson

structure Report extends Header where
  sites : Sites
  publicLiteralSite : Nat
  kdfRevision : String
  kdfEntry : String
  kdfSites : PasswordHashWork.Source.Sites
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  interpreter : String
  kdfRevision : String
  enrollmentRevision : String
  selected : Option (Bool × Bool)
  protectedInput : Option Bool
  sourceAvailableBeforeEnrollment : Option String
  deriving Lean.FromJson

structure Input where
  report : Report
  kdfSource : String
  kdfRevision : String
  enrollment : PasswordHashWork.Source.Receipt
  enrollmentRevision : String

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error)
  | enrollmentHeader (reason : PythonSource.FunctionReceipt.Error)
  | enrollmentExecution (reason : PasswordHashWork.Source.Error)
  | differentRuntime | differentCaller | differentDerivation | differentInventory | differentInvocation
  | differentSalt | differentResult | missingSelection | unknownTrial | duplicateTrial
  | missingProtection | missingPriorObservation | differentPriorSource
  deriving DecidableEq

private def publicSalt := "Cairn fixture 01"

private def Trial.check (trial : Trial) (r : Report) (e : PasswordHashWork.Source.Receipt) : Except Error Unit := do
  let [call] := trial.calls | throw .differentInvocation
  if trial.trace != [r.sites.choice,r.sites.call] || call.rounds != e.rounds then throw .differentInvocation
  let digest := if trial.public then "bf9baa1b96ceed36a3bd3d4269725c15b739157321d926469b1495d6ceb96555"
    else "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  if call.saltBytes != (if trial.public then publicSalt.utf8ByteSize else 0) || call.saltDigest != digest then
    throw .differentSalt
  let sites := e.sites
  if call.kdfTrace != [sites.imported,sites.guard,if trial.enroll then sites.derived else sites.skipped] ||
      call.resultBytes != (if trial.enroll then e.resultBytes else 0) then throw .differentResult

private def select (input : Input) (source sr rr : String) (a : Review) : Except Error Record := do
  let r := input.report
  (r.toHeader.check "witness-python-edition-salt/1" source sr rr a.toApproval).mapError Error.header
  if r.python_sha256 != a.interpreter then throw .differentRuntime
  let assignment := "salt = "
  let choice := assignment ++ "b\"" ++ publicSalt ++ "\" if use_public_salt else b\"\""
  if r.entry != "enroll_edition" || r.sites.choice != r.bodySite || r.publicLiteralSite != r.sites.choice + assignment.utf8ByteSize ||
      !r.toHeader.matchesStatements source ["value","use_public_salt","enroll","derive"]
        [(some r.sites.choice,"    ",choice), (some r.sites.call,"    ","return derive(value, salt, 640000, enroll)")] then
    throw .differentCaller
  let e := input.enrollment
  (e.toHeader.check "witness-python-password-work/1" input.kdfSource input.kdfRevision input.enrollmentRevision
    ⟨⟨"python",a.kdfRevision,r.kdfEntry⟩,a.enrollmentRevision⟩).mapError Error.enrollmentHeader
  (e.checkExecution input.kdfSource).mapError Error.enrollmentExecution
  let sites := fun (s : PasswordHashWork.Source.Sites) => [s.imported,s.guard,s.derived,s.skipped]
  if e.python_sha256 != r.python_sha256 || !e.enroll || e.rounds != 640000 || r.kdfRevision != input.kdfRevision ||
      sites r.kdfSites != sites e.sites then throw .differentDerivation
  let key := fun (t : Trial) => (t.public,t.enroll)
  if r.trials.map key != [(false,false),(false,true),(true,false),(true,true)] then throw .differentInventory
  r.trials.forM fun t => t.check r e
  let which ← CheckedInput.require .missingSelection a.selected
  let trial ← CheckedInput.lookupUnique .unknownTrial .duplicateTrial which (r.trials.map fun t => (key t,t))
  let protectedInput ← CheckedInput.require .missingProtection a.protectedInput
  return ⟨trial.enroll,protectedInput,if trial.public then some publicSalt else none⟩

def absentRule : SourceInspection.Rule Input Review Error Record where
  inspect := select
  meaning e := OneWayHashWithoutSalt e.use () ()
  decideMeaning e := decidable_of_iff _ e.absent_iff.symm

def predictableRule : SourceInspection.Rule Input Review Error Record where
  inspect input source sr rr a := do
    let e ← select input source sr rr a
    if e.generated && e.protectedInput && e.salt.isSome then
      let publication ← CheckedInput.require .missingPriorObservation a.sourceAvailableBeforeEnrollment
      if publication != sr then throw .differentPriorSource
    return e
  meaning e := OneWayHashWithPredictableSalt e.use literalOrigin () ()
  decideMeaning e := decidable_of_iff _ e.public_literal_iff.symm

end CWE.HashSalt.Source
