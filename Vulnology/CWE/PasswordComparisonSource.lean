import Vulnology.Theories.Material
import Vulnology.CWE.PasswordComparison
import Vulnology.CWE.PasswordWorkSource

namespace CWE.PasswordComparison.Source

structure Sites where
  client : Nat
  verify : Nat
  send : Nat
  lookup : Nat
  derive : Nat
  compare : Nat
  open_card : Nat
  deriving Lean.FromJson

structure Transfer where
  sender : String
  receiver : String
  account : String
  fromClientArgument : Bool
  receivedSameBytes : Bool
  deriving Lean.FromJson, DecidableEq

structure Read where
  account : String
  found : Bool
  deriving Lean.FromJson, DecidableEq

structure Derived where
  component : String
  fromReceived : Bool
  resultBytes : Nat
  deriving Lean.FromJson, DecidableEq

structure Compared where
  left : String
  right : String
  directlyReceived : Bool
  result : Bool
  deriving Lean.FromJson, DecidableEq

structure Run where
  sample : String
  account : String
  clientTrace : List Nat
  serverTrace : List Nat
  kdfTrace : List Nat
  transfer : Transfer
  read : Read
  derivation : Option Derived
  comparison : Option Compared
  opened : List String
  result : Option String
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  entry : String
  sites : Sites
  sqliteVersion : String
  kdfRevision : String
  kdfEntry : String
  kdfSites : PasswordHashWork.Source.Sites
  rounds : Nat
  saltBytes : Nat
  storedBytes : Nat
  enrollmentTrace : List Nat
  trials : List Run
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  pythonRevision : String
  sqliteVersion : String
  kdfRevision : String
  enrollmentReceipt : String
  environment : Option String
  client : Option String
  verifier : Option String
  inputRole : Option String
  storeRole : Option String
  purpose : Option String
  selected : Option String
  deriving Lean.FromJson

structure Input where
  report : Report
  kdfSource : String
  kdfRevision : String
  enrollment : PasswordHashWork.Source.Receipt
  enrollmentRevision : String

inductive Error where
  | wrongFormat | differentSource | differentReport | differentRuntime | differentLayout
  | enrollmentHeader (reason : PythonSource.FunctionReceipt.Error) | enrollmentExecution (reason : PasswordHashWork.Source.Error)
  | differentDerivation | differentStore | differentPolicy | missingPolicy | differentTrials | differentTransfer
  | differentLookup | differentTrace | differentComparison | differentEffect | missingSelection | unknownRun | duplicateRun
  deriving DecidableEq

private def layout (s : Sites) (source : String) : Bool :=
  let atSite := fun (site : Nat) (text : String) => (SourceByteSpan.mk site (site + text.utf8ByteSize)).read source == some text
  atSite s.client "client(account, password, send):" &&
  atSite s.verify "verify(account, presented, lookup, derive, compare, open_card):" &&
  atSite s.send "send(account, password)" && atSite s.lookup "lookup(account)" &&
  atSite s.derive "derive(presented, salt, rounds, True)" && atSite s.compare "compare(candidate, reference)" &&
  atSite s.open_card "open_card(account)"

private def positions (s : PasswordHashWork.Source.Sites) := [s.imported,s.guard,s.derived,s.skipped]

private def validate (i : Input) (source sr rr : String) (a : Review) : Except Error Unit := do
  let r := i.report
  if r.format != "witness-python-password-comparison/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.scope != ⟨"python",sr,"verify"⟩ then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if r.sqliteVersion.isEmpty || r.sqliteVersion != a.sqliteVersion || !SourceDigest.isSha256 r.python_sha256 ||
      r.python_sha256 != a.pythonRevision then throw .differentRuntime
  if r.entry != "verify" || !layout r.sites source then throw .differentLayout
  let e := i.enrollment
  (e.toHeader.check "witness-python-password-work/1" i.kdfSource i.kdfRevision i.enrollmentRevision
    ⟨⟨"python",a.kdfRevision,r.kdfEntry⟩,a.enrollmentReceipt⟩).mapError Error.enrollmentHeader
  (e.checkExecution i.kdfSource).mapError Error.enrollmentExecution
  if r.kdfRevision != i.kdfRevision || e.python_sha256 != r.python_sha256 || !e.enroll ||
      r.rounds != e.rounds || r.saltBytes != e.saltBytes || r.enrollmentTrace != e.trace ||
      positions r.kdfSites != positions e.sites then throw .differentDerivation
  if r.storedBytes != e.resultBytes then throw .differentStore
  for (field,expected) in [(a.environment,"public-palette"),(a.client,"presenter"),(a.verifier,"verifier"),
      (a.inputRole,"password"),(a.storeRole,"password-hash-store"),(a.purpose,"inbound-authentication")] do
    if (← CheckedInput.require .missingPolicy field) != expected then throw .differentPolicy
  if r.trials.map Run.sample != ["matching","different","no-record"] then throw .differentTrials

private def validateRun (r : Report) (t : Run) : Except Error Unit := do
  let known := t.sample != "no-record"
  let matched := t.sample == "matching"
  let account := if known then "public-card" else "empty-card"
  if t.account != account || t.transfer != ⟨"presenter","verifier",account,true,true⟩ then throw .differentTransfer
  if t.read != ⟨account,known⟩ then throw .differentLookup
  let s := r.sites
  let serverTrace := [s.lookup] ++ (if known then [s.derive,s.compare] else []) ++ (if matched then [s.open_card] else [])
  if t.clientTrace != [s.send] || t.serverTrace != serverTrace then throw .differentTrace
  if t.kdfTrace != (if known then r.enrollmentTrace else []) ||
      t.derivation != (if known then some ⟨"verifier",true,r.storedBytes⟩ else none) then throw .differentDerivation
  if t.comparison != (if known then some ⟨"server-derived","database-read",false,matched⟩ else none) then throw .differentComparison
  if t.opened != (if matched then [account] else []) ||
      t.result != (if matched then some "public blue" else none) then throw .differentEffect

inductive Origin where | word | candidate | stored deriving DecidableEq

structure Evidence where
  observed : Receipt String String Origin
  opened : Bool

private def bind (i : Input) (source sr rr : String) (a : Review) : Except Error Evidence := do
  validate i source sr rr a
  let r := i.report
  r.trials.forM (validateRun r)
  let key ← CheckedInput.require .missingSelection a.selected
  let t ← CheckedInput.lookupUnique .unknownRun .duplicateRun key (r.trials.map fun trial => (trial.sample,trial))
  let wire := t.transfer
  let record := if t.read.found then some (Reference.mk wire.receiver t.read.account Origin.stored) else none
  let checks := t.comparison.map fun cmp => Check.mk wire.receiver t.account Origin.candidate Origin.stored cmp.result .inboundAuthentication
  return ⟨⟨wire.sender,wire.receiver,t.account,.word,t.derivation.toList.map (fun d => ⟨d.component,.word,.candidate⟩),
    some (wire.sender,wire.receiver,.word),record,checks⟩,t.opened == [t.account]⟩

def clientRule : SourceInspection.Rule Input Review Error Evidence where
  inspect := bind
  meaning e := UseOfPasswordHashInsteadOfPasswordForAuthentication e.observed
  decideMeaning _ := inferInstance

def verifierRule : SourceInspection.Rule Input Review Error Evidence where
  inspect := bind
  meaning e := e.observed.pattern .verifier
  decideMeaning _ := inferInstance

def grantRule : SourceInspection.Rule Input Review Error Evidence where
  inspect := bind
  meaning e := e.opened = true ∧ e.observed.compared.any Check.equal = true
  decideMeaning _ := inferInstance

end CWE.PasswordComparison.Source
