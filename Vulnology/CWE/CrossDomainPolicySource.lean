import Vulnology.Theories.Material
import Vulnology.CWE.CrossDomainPolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceXmlTags
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.CheckedInput

namespace CWE.CrossDomainPolicy.Adobe

structure Entry where
  domain : String
  secure : Bool
  site : Nat
  deriving Lean.FromJson

structure Trial where
  domain : String
  scheme : String
  listed : Bool
  permits : Bool
  deriving Lean.FromJson, BEq

structure Report where
  format : String
  source_sha256 : String
  readerRevision : String
  rootSite : Nat
  controlSite : Nat
  mode : String
  entries : List Entry
  trials : List Trial
  deriving Lean.FromJson

structure Deployment where
  target : String
  scheme : String
  path : String
  sourceRevision : String
  clientAppliesPolicy : Option Bool
  deriving Lean.FromJson

structure Use where
  target : String
  resource : String
  operation : String
  peer : String
  scheme : String
  deriving Lean.FromJson, BEq

structure Trust where
  use : Use
  trusted : Option Bool
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  readerRevision : String
  deployment : Option Deployment
  use : Use
  trust : Option Trust
  deriving Lean.FromJson

inductive Error where
  | format | differentSource | differentReport | differentReader | unsupportedMode | invalidEntries
  | differentXML | differentTrials | missingDeployment | differentDeployment | unknownEnforcement
  | unobservedEnforcement | differentUse | unknownTrial | missingTrust | differentTrust | unknownTrust
  deriving DecidableEq

private def hostname (s : String) : Bool := Id.run do
  let parts := SourceTextFields.split (· == '.') s.toList
  let letter := fun (c : Char) => ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9')
  return s.length ≤ 253 && parts.length ≥ 2 && parts.all (fun part =>
    part.length ≤ 63 && part.head?.any letter && part.getLast?.any letter &&
      part.all (fun c => letter c || c == '-'))

private def tags (r : Report) : List SourceXML.Tag :=
  let entries := r.entries.flatMap fun e => [
    SourceXML.Tag.mk "allow-access-from" [("domain",e.domain),("secure",toString e.secure)] (some e.site),
    ⟨"/allow-access-from",[],none⟩]
  [⟨"cross-domain-policy",[],some r.rootSite⟩,
   ⟨"site-control",[("permitted-cross-domain-policies",r.mode)],some r.controlSite⟩,⟨"/site-control",[],none⟩] ++
    entries ++ [⟨"/cross-domain-policy",[],none⟩]

private def trials (r : Report) : List Trial :=
  ["studio.invalid","gallery.invalid","archive.invalid","catalog.invalid"].flatMap fun domain =>
    let matchesDomain := r.entries.filter (fun e => e.domain == domain)
    ["https","http"].map fun scheme => ⟨domain,scheme,!matchesDomain.isEmpty,
      r.mode == "master-only" && matchesDomain.any (fun e => scheme == "https" || !e.secure)⟩

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Assessment := do
  if r.format != "witness-adobe-master-policy/1" then throw .format
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.scope.revision != sr ||
      a.scope.language != "xml" || a.scope.callable != "cross-domain-policy" then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if !SourceDigest.isSha256 r.readerRevision || r.readerRevision != a.readerRevision then throw .differentReader
  if !(["master-only","none"].contains r.mode) then throw .unsupportedMode
  let domains := r.entries.map Entry.domain
  if !domains.all hostname || domains.eraseDups.length != domains.length then throw .invalidEntries
  if source.utf8ByteSize > 32768 || !SourceXML.matchesTags source none (tags r) then throw .differentXML
  if r.trials != trials r then throw .differentTrials
  let d ← CheckedInput.require .missingDeployment a.deployment
  if d.sourceRevision != sr || !hostname d.target || d.scheme != "https" || d.path != "/crossdomain.xml" then
    throw .differentDeployment
  let enforced ← CheckedInput.require .unknownEnforcement d.clientAppliesPolicy
  if !enforced then throw .unobservedEnforcement
  let u := a.use
  if u.target != d.target || u.operation != "read-data" || u.resource.isEmpty then throw .differentUse
  let t ← CheckedInput.require .unknownTrial (r.trials.find? fun t => t.domain == u.peer && t.scheme == u.scheme)
  let trust ← CheckedInput.require .missingTrust a.trust
  if trust.use != u then throw .differentTrust
  let trusted ← CheckedInput.require .unknownTrust trust.trusted
  return ⟨sr,some d.sourceRevision,d.target,u.peer,domains,t.domain,some t.permits,trust.use.peer,some trusted⟩

def rule : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect
  meaning a := PermissiveCrossDomainPolicy a.model ()
  decideMeaning _ := inferInstance

end CWE.CrossDomainPolicy.Adobe
