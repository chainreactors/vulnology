import Vulnology.Theories.Material
import Vulnology.Mod.PackagedArtifacts
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.PackagedArtifacts.Python

open PythonSource.FunctionReceipt

structure Input where
  kind : Kind
  generate : Bool
  front : Bool
  send : Bool
  deriving Lean.FromJson, BEq

structure Archive where
  name : String
  revision : String
  holds : Bool
  recipients : List String
  deriving Lean.FromJson, BEq

structure Trial extends Input where
  created : Bool
  containers : List Archive
  deriving Lean.FromJson

structure Repository where
  gitRevision : String
  commits : List String
  firstCard : String
  lastCard : String
  deriving Lean.FromJson

structure Core where
  readerRevision : String
  classification : String
  elfType : Nat
  segmentType : Nat
  owner : String
  state : List Nat
  revision : String
  deriving Lean.FromJson

structure ACL where
  resource : String
  action : String
  actors : List String
  decisions : List Bool
  revision : String
  deriving Lean.FromJson

structure Report extends Header where
  repository : Repository
  core : Core
  acl : ACL
  trials : List Trial
  deriving Lean.FromJson

structure Selection where
  invocation : Input
  container : String
  actor : String
  deriving Lean.FromJson, BEq

structure Authority extends Selection where
  revision : String
  allowed : Option Bool
  deriving Lean.FromJson

/-- ELF ET_CORE identifies a file type. A stronger assertion that the public note is a core
of the simulated machine is independent. The replay never samples a real process. -/
structure CoreMeaning where
  machine : String
  imageRevision : String
  isDiagnosticImage : Option Bool
  deriving Lean.FromJson

structure Review extends Approval where
  selected : Selection
  authority : Option Authority
  coreMeaning : Option CoreMeaning
  gitRevision : String
  readerRevision : String
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | differentSource | differentVerifier | invalidRepository
  | invalidCore | invalidACL | differentTrials | differentProduction | differentContainer | differentDelivery
  | unknownTrial | unknownContainer | unknownActor | missingAuthority | differentAuthority | unknownAuthorization
  | missingCoreMeaning | differentCoreMeaning | unknownCoreMeaning
  deriving DecidableEq

private def displayRevision : Kind → String
  | .repository => "a5cae09baf83530133cbfc07c468b35cda7f69810645a5020877a820fbdaa99b"
  | .coreDump => "8de1c8789d524641b64feacdaac6fb32959222231a11abbc90b8217710e9a446"
  | .accessList => "891f4dbf9d831d61b0d4bd1700a349b9d7660701a3ab3b428c5e16daa76846be"

private def reserveRevision : Kind → String
  | .repository => "6d29d859b4b5bf107a97648ebcebd8076901c8ca6e359de1e8206736b66c6802"
  | .coreDump => "675e9c1b49ee7dc55042386b05780edee538c3b162054597f6afcf72aafd6aaa"
  | .accessList => "1b3e8e8340022032703fa7cf4cdb92c256d8455330bb2b786bf2512acac5c0ce"

private def inputs : List Input := [Kind.repository,.coreDump,.accessList].flatMap fun k =>
  let generate := k == .coreDump
  [⟨k,generate,true,true⟩,⟨k,generate,false,true⟩,⟨k,generate,true,false⟩] ++
    (if generate then [⟨k,false,true,true⟩] else [])

private def Trial.check (t : Trial) : Except Error Unit := do
  if t.created != t.generate then throw .differentProduction
  let [display,reserve] := t.containers | throw .differentContainer
  let displayHash := if t.front then displayRevision t.kind else "00ded706b3b555dbb66d8a5f30df18f2f49c0325debe50c9eb2ae2b27252403a"
  let reserveHash := if !t.front then reserveRevision t.kind else "35bf4b28354398b33fdbfbcab3d8697dd860d5191c9b85941d329d3786c7f220"
  if display.name != "display" || reserve.name != "reserve" || display.revision != displayHash || reserve.revision != reserveHash ||
      display.holds != t.front || reserve.holds == t.front then throw .differentContainer
  if display.recipients != (if t.send then ["reader"] else []) || !reserve.recipients.isEmpty then throw .differentDelivery

private def Report.materials (r : Report) (a : Review) : Except Error Unit := do
  if !SourceDigest.isSha256 r.repository.gitRevision || r.repository.gitRevision != a.gitRevision ||
      !SourceDigest.isSha256 r.core.readerRevision || r.core.readerRevision != a.readerRevision then throw .differentVerifier
  if r.repository.commits != ["eeb880d111e54bd689c52d5a5a8958b005ea09c4","5c20f62ae6e07cee80a4424dae34a56c42cf40fc"] ||
      r.repository.firstCard != "red" || r.repository.lastCard != "blue" then throw .invalidRepository
  if r.core.classification != "ELF64 core x86-64" || r.core.elfType != 4 || r.core.segmentType != 4 ||
      r.core.owner != "CARDVM" || r.core.state != [5,8] ||
      r.core.revision != "2bbe586c7bf0c82edbeefbcd42a8459a0e1eb622f7ec9290bc57a338c3dc0553" then throw .invalidCore
  if r.acl.resource != "card" || r.acl.action != "paint" || r.acl.actors != ["reader","editor"] ||
      r.acl.decisions != [false,true] || r.acl.revision != "4a0c15306708191f3ac507f246734d3eb0c6a99a6cadd28e8f62bc36f6d64333" then throw .invalidACL

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Observation := do
  (r.toHeader.check "witness-python-card-package/1" source sr rr a.toApproval).mapError .header
  if !r.toHeader.matchesStatements source ["supplied","create","pack","mail","generate","front","send"] [
      (some r.bodySite,"    ","item = create() if generate else supplied"),
      (none,"    ","display = pack(\"display\", item if front else ())"),
      (none,"    ","reserve = pack(\"reserve\", () if front else item)"),
      (none,"    ","if send:"),(none,"        ","mail(display)")] then throw .differentSource
  r.materials a
  if r.trials.map Trial.toInput != inputs then throw .differentTrials
  r.trials.forM Trial.check
  let t ← CheckedInput.require .unknownTrial (r.trials.find? (fun v => v.toInput == a.selected.invocation))
  let c ← CheckedInput.require .unknownContainer (t.containers.find? (fun v => v.name == a.selected.container))
  if !["reader","editor"].contains a.selected.actor then throw .unknownActor
  let intent ← CheckedInput.require .missingAuthority a.authority
  if intent.toSelection != a.selected || intent.revision != c.revision then throw .differentAuthority
  let allowed ← CheckedInput.require .unknownAuthorization intent.allowed
  let kind ← match t.kind with
    | .coreDump => do
      let meaning ← CheckedInput.require .missingCoreMeaning a.coreMeaning
      if meaning.imageRevision != r.core.revision || meaning.machine != r.core.owner then throw .differentCoreMeaning
      let reviewed ← CheckedInput.require .unknownCoreMeaning meaning.isDiagnosticImage
      pure (if reviewed then some Kind.coreDump else none)
    | .repository => pure (some Kind.repository)
    | .accessList => pure (some Kind.accessList)
  return ⟨kind,t.created,c.holds,c.recipients.contains a.selected.actor,some allowed⟩

def rule (k : Kind) : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning v := exposed k v.model ()
  decideMeaning _ := inferInstance

def repositoryRule := rule .repository
def coreRule := rule .coreDump
def aclRule := rule .accessList

end CWE.PackagedArtifacts.Python
