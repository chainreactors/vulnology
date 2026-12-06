import Vulnology.Theories.Material
import Vulnology.CWE.BrowserControlMethod
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput

namespace CWE.BrowserControl.TypeLibrary

structure Method where
  id : Nat
  name : String
  restricted : Bool
  invocation : String
  result : String
  parameters : Nat
  deriving Lean.FromJson, DecidableEq

structure Surface where
  library : String
  className : String
  classId : String
  controlFlag : Bool
  defaultInterface : String
  interfaceId : String
  dispatchable : Bool
  methods : List Method
  deriving Lean.FromJson

structure Sites where
  EditionViewer : Nat
  IEditionCard : Nat
  LocalTone : Nat
  CatalogTone : Nat
  InternalTone : Nat
  deriving Lean.FromJson

structure Host where
  name : String
  purpose : String
  spheres : List String
  actor : String
  deriving Lean.FromJson, DecidableEq

structure Binding where
  id : Nat
  name : String
  effect : String
  target : String
  «protected» : Bool
  grant : List String
  deriving Lean.FromJson, DecidableEq

structure Trial where
  host : String
  actor : String
  id : Nat
  outside : Bool
  policyAdmission : Bool
  deriving Lean.FromJson, DecidableEq

structure Environment where
  compiler : String
  headers : String
  typelib : String
  deployment : String
  deriving Lean.FromJson, DecidableEq

structure Report extends Environment where
  format : String
  source_sha256 : String
  version : String
  sites : Sites
  surface : Surface
  hosts : List Host
  bindings : List Binding
  trials : List Trial
  deriving Lean.FromJson

structure Contract where
  host : String
  id : Nat
  actor : String
  purpose : Option String
  effect : Option String
  target : Option String
  policyApplies : Option Bool
  outsideAudience : Option Bool
  permitted : Option Bool
  deriving Lean.FromJson

structure Review extends Environment where
  scope : SourcePolicy.Scope
  reportRevision : String
  hosts : List Host
  bindings : List Binding
  selected : String
  member : Nat
  contract : Option Contract
  deriving Lean.FromJson

inductive Error where
  | source | report | environment | surface | sites | policy | bindings | trials | unknownHost | unknownMethod
  | unknownContract | differentOccurrence | unknownWebUse | differentWebUse | unknownCapability | unboundPolicy
  | unknownAudience | unknownPermission
  deriving DecidableEq

private def methods : List Method :=
  [⟨1,"LocalTone",false,"method","I4",0⟩,⟨2,"CatalogTone",false,"method","I4",0⟩,⟨3,"InternalTone",true,"method","I4",0⟩]

private def trialFor (h : Host) (m : Method) (b : Binding) : Trial :=
  ⟨h.name,h.actor,m.id,!h.spheres.contains b.target,!m.restricted && b.grant.contains h.actor⟩

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Assessment := do
  if r.format != "witness-control-type-library/1" || r.source_sha256 != sr || a.scope.revision != sr ||
      sr != "677775a6cb1eb2a2b719c31a42e8765b2478700e485d4796a251e82a643372a0" || a.scope.language != "idl" then throw .source
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .report
  if r.toEnvironment != a.toEnvironment || ![r.compiler,r.headers,r.typelib,r.deployment].all SourceDigest.isSha256 ||
      r.version != "Wine IDL Compiler version 11.5" || r.headers != "656fcfdf0c39c9a76f068c43933c8756991ca94960d4a78af9379e75d1992f57" ||
      r.deployment != "8be7bc1991425768e53c062579f6670b0725f8a29ba3f81eded60cdbb228c510" then throw .environment
  let f := r.surface
  if f.library != "EditionCard" || f.className != "EditionViewer" || f.classId != "586cfca2-52cf-4d6b-93c8-63cc55bb0302" ||
      !f.controlFlag || !f.dispatchable || f.defaultInterface != "IEditionCard" || f.interfaceId != "586cfca2-52cf-4d6b-93c8-63cc55bb0301" ||
      f.methods != methods then throw .surface
  if ![(r.sites.EditionViewer,f.className),(r.sites.IEditionCard,f.defaultInterface),(r.sites.LocalTone,"LocalTone"),
      (r.sites.CatalogTone,"CatalogTone"),(r.sites.InternalTone,"InternalTone")].all (fun (pos,name) => SourceByteSpan.identifier source pos name)
      then throw .sites
  if r.hosts != a.hosts || r.bindings != a.bindings || !(r.hosts.map Host.name).Nodup ||
      !(r.hosts.all fun h => ["web-browser","desktop"].contains h.purpose && !h.actor.isEmpty && !h.spheres.isEmpty) then throw .policy
  if r.bindings.map (fun b => (b.id,b.name)) != methods.map (fun m => (m.id,m.name)) ||
      !(r.bindings.all fun b => b.effect == "read public marker" && !b.target.isEmpty) then throw .bindings
  let expected := r.hosts.flatMap (fun h => (methods.zip r.bindings).map (fun (m,b) => trialFor h m b))
  if r.trials != expected then throw .trials
  let host ← CheckedInput.require .unknownHost (r.hosts.find? (fun h => h.name == a.selected))
  let (m,b) ← CheckedInput.require .unknownMethod ((methods.zip r.bindings).find? (fun p => p.1.id == a.member))
  let c ← CheckedInput.require .unknownContract a.contract
  if c.host != host.name || c.actor != host.actor || c.id != m.id || a.scope.callable != m.name then throw .differentOccurrence
  let use ← CheckedInput.require .unknownWebUse c.purpose
  if use != host.purpose then throw .differentWebUse
  if c.effect != some b.effect || c.target != some b.target then throw .unknownCapability
  if c.policyApplies != some true then throw .unboundPolicy
  let outside ← CheckedInput.require .unknownAudience c.outsideAudience
  let permitted ← CheckedInput.require .unknownPermission c.permitted
  let t := trialFor host m b
  return ⟨⟨!m.restricted,outside,b.protected,t.policyAdmission,permitted⟩,f.controlFlag,use == "web-browser",b.target,host.spheres⟩

def rule : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect
  meaning a := ExposedUnsafeActiveXMethod a.model APICapability.request
  decideMeaning _ := inferInstance

end CWE.BrowserControl.TypeLibrary
