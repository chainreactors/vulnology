import Vulnology.Theories.Material
import Vulnology.CWE.CWE1065ServerResourceManagement
import Vulnology.CWE.JavaCallSites
import Vulnology.Theories.CheckedAssessment

namespace CWE.ServerResources.Java

open JavaObjectMethod

/-- Deployment distinguishes the service behind an invocation, even for two
objects implementing the same Java interface. Each site binds an overload
by its declaring type, name and ordered erased parameter types. -/
structure Endpoint where
  service : String
  method : Calls.ExactSignature
  deriving DecidableEq, Lean.FromJson

inductive Deployment where | standalone | hosted (server : String)
  deriving Lean.FromJson

inductive UseKind where | other | lowLevel (operation : String)
  deriving Lean.FromJson

structure Binding where
  endpoint : Endpoint
  kind : UseKind
  deriving Lean.FromJson

structure Offer where
  server : String
  operation : String
  endpoint : Endpoint
  deriving Lean.FromJson

structure Review extends JavaObjectMethod.Approval where
  deployment : Deployment
  bindings : List (Nat × Binding)
  available : List Offer
  deriving Lean.FromJson

inductive Error where
  | source (error : JavaObjectMethod.Error) | missingReview | invalidDeployment | invalidOffer
  | missingBinding (site : Nat) | ambiguousBinding (site : Nat) | differentTarget (site : Nat)
  | invalidOperation (site : Nat) | extraBindings
  deriving DecidableEq

abbrev Use := ProhibitedCode.Use Unit Nat Endpoint

structure Evidence where
  server : Option String
  calls : List (Use × String)
  available : List Offer

def Endpoint.valid (e : Endpoint) : Bool := !e.service.isEmpty && e.method.valid

def inspect (r : Calls.Report) (source sr rr : String) (a : Option Review) : Except Error Evidence := do
  let review ← CheckedInput.require .missingReview a
  let calls ← (r.checked "witness-java-calls/2" source sr rr (some review.toApproval)).mapError Error.source
  let server ← match review.deployment with
    | .standalone => pure none
    | .hosted name => if name.isEmpty then throw .invalidDeployment else pure (some name)
  if review.available.any (fun o => o.server.isEmpty || o.operation.isEmpty || !o.endpoint.valid) then
    throw .invalidOffer
  let mut lowLevel := []
  for c in calls do
    let target ← c.exactTarget.mapError Error.source
    let b ← CheckedInput.lookupUnique (.missingBinding c.site) (.ambiguousBinding c.site) c.site review.bindings
    if b.endpoint.service.isEmpty || b.endpoint.method != target then throw (.differentTarget c.site)
    match b.kind with
    | .other => pure ()
    | .lowLevel op =>
      if op.isEmpty then throw (.invalidOperation c.site)
      lowLevel := (⟨(), c.site, b.endpoint⟩, op) :: lowLevel
  if calls.length != review.bindings.length then throw .extraBindings
  return ⟨server, lowLevel.reverse, review.available⟩

def Evidence.endpoints (e : Evidence) (server op : String) : List Endpoint :=
  (e.available.filter fun o => o.server == server && o.operation == op).map (·.endpoint)

def Evidence.model (e : Evidence) : ServerResources Unit Nat Endpoint String String where
  lowLevelCalls := e.calls
  deployed _ server := e.server = some server
  provides _ server op endpoint := endpoint ∈ e.endpoints server op

abbrev Evidence.violation (e : Evidence) := RuntimeResourceManagementInServerComponent e.model

def check (e : Evidence) := e.server.any fun server => e.calls.any fun (use, op) =>
  let offered := e.endpoints server op
  !offered.isEmpty && decide (use.target ∉ offered)

theorem correct (e : Evidence) : check e = true ↔ e.violation := by
  cases server : e.server with
  | none => simp [check, Evidence.violation, RuntimeResourceManagementInServerComponent, bypassesAPI, Evidence.model, server]
  | some name =>
    simp [check, Evidence.violation, RuntimeResourceManagementInServerComponent, bypassesAPI, Evidence.model, server,
      ← List.isEmpty_eq_false_iff_exists_mem]

def assess (r source sr rr a) := (inspect r source sr rr a).map check

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.ServerResources.Java
