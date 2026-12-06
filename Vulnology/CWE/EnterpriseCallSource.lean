import Vulnology.Theories.Material
import Vulnology.CWE.EnterpriseCallObservation
import Vulnology.CWE.ServerResourceManagementSource
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceInspectionRule

namespace CWE.EnterpriseCalls.Java

open JavaObjectMethod
open ServerResources.Java (Endpoint)

/-- Deployment supplies the identity behind each receiver (including any
container-provided facility). Javac supplies the actual selected overload. -/
structure Review extends ServerResources.Java.Review where
  scope : SourcePolicy.Scope
  component : Option Component
  selectedSite : Option Nat
  beanStandard : Option CallerSpecification.Standard
  standardApplies : Option Bool
  deriving Lean.FromJson

inductive Error where
  | calls (reason : ServerResources.Java.Error) | wrongScope | unknownComponent | inconsistentDeployment
  | missingSite | unknownSite | unsupportedCall | wrongOperation | wrongFacility | unidentifiedService
  | missingStandard | unknownStandard | unknownApplicability
  deriving DecidableEq

inductive Route where | direct | dataSource | managed
  deriving DecidableEq

inductive Capability where | connection | openPeer | awaitPeer
  deriving DecidableEq

private def Capability.facet : Capability → Facility
  | .connection => .connection
  | .openPeer | .awaitPeer => .socket

private def capability : String → Option Capability
  | "acquire-connection" => some .connection
  | "open-peer" => some .openPeer
  | "await-peer" => some .awaitPeer
  | _ => none

structure Operation where
  capability : Capability
  route : Route
  socketDecision : Option ProhibitedCode.Decision

/-- Normative socket classifications implement Enterprise Beans Core 4.0
§15.2.2, restricted here to the exact single-argument client connect and the
zero-argument server accept overload. -/
private def operation (m : Calls.ExactSignature) : Option Operation :=
  match m.owner, m.name, m.parameterTypes with
  | "java.sql.DriverManager","getConnection",["java.lang.String"] => some ⟨.connection,.direct,none⟩
  | "javax.sql.DataSource","getConnection",[] => some ⟨.connection,.dataSource,none⟩
  | "java.net.Socket","connect",["java.net.SocketAddress"] => some ⟨.openPeer,.direct,some .permitted⟩
  | "java.net.ServerSocket","accept",[] => some ⟨.awaitPeer,.direct,some .prohibited⟩
  | _,_,_ => none

abbrev Selected := Observation Endpoint × Operation

def inspect (r : Calls.Report) (source sr rr : String) (a : Review) : Except Error Selected := do
  let e ← (ServerResources.Java.inspect r source sr rr (some a.toReview)).mapError Error.calls
  if a.scope.revision != sr || a.scope.language != "java" || a.scope.callable != r.method.owner ++ "." ++ r.method.name then
    throw .wrongScope
  let component ← CheckedInput.require .unknownComponent a.component
  if (component == .standalone) != e.server.isNone then throw .inconsistentDeployment
  let site ← CheckedInput.require .missingSite a.selectedSite
  let b ← CheckedInput.lookupUnique .unknownSite .unknownSite site a.bindings
  -- Validate the complete catalogue before choosing a site. Only the reviewed
  -- service identity can make a user-defined framework method an alternative.
  let offers ← e.available.mapM fun offer => do
    let cap ← CheckedInput.require .wrongFacility (capability offer.operation)
    if let some known := operation offer.endpoint.method then
      if known.capability != cap || known.route == .direct then throw .wrongFacility
    return (offer,cap)
  let localOffers := offers.filter fun (o,_) => e.server == some o.server
  let op ← match operation b.endpoint.method with
    | some native => pure native
    | none => do
      let cap ← CheckedInput.lookupUnique .unsupportedCall .wrongFacility b.endpoint
        (localOffers.map fun (o,cap) => (o.endpoint,cap))
      pure ⟨cap,.managed,none⟩
  let offered := (localOffers.filter fun (_,cap) => cap == op.capability).map fun (o,_) => o.endpoint
  let direct ← match b.kind with
    | .lowLevel name =>
      if capability name != some op.capability || op.route == .managed then throw .wrongOperation
      pure true
    | .other =>
      if op.route == .direct then throw .wrongOperation
      if component != .standalone && !offered.contains b.endpoint then throw .unidentifiedService
      pure false
  return (⟨⟨(),site,b.endpoint⟩,component,op.capability.facet,direct,offered⟩,op)

def rule (kind : Facility) : SourceInspection.Rule Calls.Report Review Error (Observation Endpoint) where
  inspect r source sr rr a := return (← inspect r source sr rr a).1
  meaning e := e.model.bypass kind e.use
  decideMeaning _ := inferInstance

structure BeanEvidence where
  call : Observation Endpoint
  ruling : Option (ProhibitedCode.Decision × Bool)

/-- Only an observed non-bean component or a non-socket operation can reach
the out-of-scope branch in the inspector. It supplies no applicable rule. -/
def BeanEvidence.spec (e : BeanEvidence) : CodeUseSpecification.Model Unit Nat Endpoint :=
  match e.ruling with
  | none => ⟨⟨(),[]⟩,[],ejb40,fun _ => False⟩
  | some (d,a) => e.call.spec d a false

def BeanEvidence.finding (e : BeanEvidence) :=
  EJBUseOfSockets e.call.model e.spec e.call.use

instance (e : BeanEvidence) : Decidable e.finding := by
  cases h : e.ruling with
  | none =>
    exact isFalse (by simp [BeanEvidence.finding, EJBUseOfSockets, EnterpriseBean.violates, BeanEvidence.spec,h])
  | some pair =>
    obtain ⟨d,a⟩ := pair
    simp only [BeanEvidence.finding,BeanEvidence.spec,h]
    infer_instance

def bean : SourceInspection.Rule Calls.Report Review Error BeanEvidence where
  inspect r source sr rr a := do
    let (call,op) ← inspect r source sr rr a
    if call.component != .enterpriseBean then return ⟨call,none⟩
    let some d := op.socketDecision | return ⟨call,none⟩
    let standard ← CheckedInput.require .missingStandard a.beanStandard
    if standard != ejb40 then throw .unknownStandard
    return ⟨call,some (d,← CheckedInput.require .unknownApplicability a.standardApplies)⟩
  meaning := BeanEvidence.finding
  decideMeaning _ := inferInstance

end CWE.EnterpriseCalls.Java
