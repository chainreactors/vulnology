import Vulnology.Theories.Material
import Vulnology.CWE.ApiCapability
import Vulnology.Theories.JavacIdentity
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceInspectionRule

namespace CWE.APICapability.JMX
open JavaObjectMethod

inductive Effect where | readMarker | clearMarker
  deriving DecidableEq, Lean.FromJson

structure Method where
  method : String
  effect : Effect
  fieldSite : Nat
  deriving DecidableEq, Lean.FromJson

structure Operation where
  method : String
  returnType : String
  audience : String
  reader : Bool
  editor : Bool
  deriving DecidableEq, Lean.FromJson

structure Surface where
  surface : String
  interface : String
  operations : List Operation
  deriving DecidableEq, Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  compiler : Compiler
  owner : String
  field : String
  methods : List Method
  surfaces : List Surface
  deriving Lean.FromJson

structure Selection where
  surface : String
  method : String
  actor : String
  deriving DecidableEq, Lean.FromJson

structure Deployment extends Selection where
  externalActor : Option Bool
  authoritativeGate : Option Bool
  deriving Lean.FromJson

structure Capability extends Method where
  owner : String
  field : String
  integrityRequired : Option Bool
  deriving Lean.FromJson

structure Authority where
  surface : String
  method : String
  externalAudience : Option (List String)
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  compiler : Compiler
  selected : Selection
  deployment : Option Deployment
  capability : Option Capability
  authority : Option Authority
  deriving Lean.FromJson

inductive Error where
  | format | source | report | compiler | methods | surfaces | unknownSurface | unknownMethod | unknownActor
  | missingDeployment | differentDeployment | unknownBoundary | unknownGate | incompleteAdmission
  | missingCapability | differentCapability | unknownIntegrity | missingAuthority | differentAuthority
  | unknownAudience | invalidAudience
  deriving DecidableEq

private def preview : Operation := ⟨"preview","int","reader editor",true,true⟩
private def broad : Operation := ⟨"clearCard","void","reader editor",true,true⟩
private def limited : Operation := ⟨"clearCard","void","editor",false,true⟩

private def inventory (r : Report) (source : String) : Except Error Unit := do
  if r.owner != "sample.CardDesk.Board" || r.field != "marker" ||
      r.methods != [⟨"preview",.readMarker,861⟩,⟨"clearCard",.clearMarker,905⟩,⟨"localClear",.clearMarker,954⟩] ||
      !r.methods.all (fun m => SourceByteSpan.identifier source m.fieldSite r.field) then throw .methods
  if r.surfaces != [⟨"broad","sample.CardDesk$Broad",[broad,preview]⟩,
      ⟨"limited","sample.CardDesk$Limited",[limited,preview]⟩,⟨"preview","sample.CardDesk$Preview",[preview]⟩]
    then throw .surfaces

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Observation := do
  if r.format != "witness-jmx-card-desk/1" then throw .format
  if sr != "04c5e65bd1760e26123a80d9bf41de99cd6b2149ce1195957c715a37620d9bba" ||
      r.source_sha256 != sr || a.scope != ⟨"java",sr,"sample.CardDesk.Board"⟩ then throw .source
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .report
  if !r.compiler.matches a.compiler 3 then throw .compiler
  inventory r source
  let s ← CheckedInput.require .unknownSurface (r.surfaces.find? (fun v => v.surface == a.selected.surface))
  let m ← CheckedInput.require .unknownMethod (r.methods.find? (fun v => v.method == a.selected.method))
  if !["reader","editor"].contains a.selected.actor then throw .unknownActor
  let deployment ← CheckedInput.require .missingDeployment a.deployment
  if deployment.toSelection != a.selected then throw .differentDeployment
  let outside ← CheckedInput.require .unknownBoundary deployment.externalActor
  let gate ← CheckedInput.require .unknownGate deployment.authoritativeGate
  if !gate then throw .incompleteAdmission
  let cap ← CheckedInput.require .missingCapability a.capability
  if cap.owner != r.owner || cap.field != r.field || cap.toMethod != m then throw .differentCapability
  let protectedField ← CheckedInput.require .unknownIntegrity cap.integrityRequired
  let auth ← CheckedInput.require .missingAuthority a.authority
  if auth.surface != s.surface || auth.method != m.method then throw .differentAuthority
  let audience ← CheckedInput.require .unknownAudience auth.externalAudience
  if !audience.Nodup || !audience.all (["reader","editor"].contains ·) then throw .invalidAudience
  let op := s.operations.find? (fun v => v.method == m.method)
  let admitted := op.any (fun v => if a.selected.actor == "reader" then v.reader else v.editor)
  return ⟨op.isSome,outside,m.effect == .clearMarker && protectedField,admitted,audience.contains a.selected.actor⟩

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning e := ExposedDangerousMethodOrFunction e.model request
  decideMeaning _ := inferInstance

end CWE.APICapability.JMX
