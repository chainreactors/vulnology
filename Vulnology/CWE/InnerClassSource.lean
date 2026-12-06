import Vulnology.Theories.Material
import Vulnology.Mod.InnerClass
import Vulnology.CWE.JavaObjectMethod
import Vulnology.Theories.SourceInspectionRule

namespace CWE.InnerClass.Java

open JavaObjectMethod

structure Field where
  owner : String
  field : String
  site : Nat
  deriving Lean.FromJson, BEq

structure Decl extends Field where
  member : Bool
  staticMember : Bool
  privateMember : Bool
  deriving Lean.FromJson, BEq

structure Stored where
  field : String
  flags : Nat
  deriving Lean.FromJson, BEq

structure InnerAttribute where
  member : String
  outer : String
  flags : Nat
  deriving Lean.FromJson, BEq

structure Binary where
  binary : String
  major : Nat
  flags : Nat
  fields : List Stored
  inner : List InnerAttribute
  nestHosts : List String
  nestMembers : List String
  syntheticStaticMethods : Nat
  revision : String
  deriving Lean.FromJson

structure Target where
  release : Nat
  classes : List Binary
  deriving Lean.FromJson

structure Report extends Header where
  metadataReader : String
  readSite : Nat
  fields : List Decl
  targets : List Target
  deriving Lean.FromJson

structure Classification where
  item : Field
  carrier : String
  release : Nat
  sensitive : Option Bool
  intendedPrivate : Option Bool
  deriving Lean.FromJson

structure Review extends Approval where
  metadataReader : String
  classRevisions : List String
  release : Nat
  carrier : String
  item : Field
  classification : Option Classification
  deriving Lean.FromJson

inductive Error where
  | header (reason : JavaObjectMethod.Error) | differentSource | differentSymbols | differentReader | differentClasses
  | differentTarget | differentMembership | differentField | differentLowering | unknownTarget | unknownCarrier
  | unknownItem | unknownClassification | differentClassification | unknownSensitivity | unknownPrivacy
  deriving DecidableEq

private def outer := "sample/ColourCard"
private def slip := outer ++ "$Slip"
private def fixed := outer ++ "$Fixed"
private def internal (name : String) := String.mk (name.toList.map (fun c => if c = '.' then '/' else c))

private def decls : List Decl := [
  ⟨⟨"sample.ColourCard","shade",65⟩,false,false,false⟩,
  ⟨⟨"sample.ColourCard$Slip","stamp",128⟩,true,false,true⟩,
  ⟨⟨"sample.ColourCard$Fixed","stamp",245⟩,true,true,true⟩]

/-- Expected metadata applies to the reviewed compiler and exactly this source revision. -/
private def Target.check (target : Target) : Except Error Unit := do
  let legacy := target.release == 8
  if !legacy && target.release != 17 then throw .differentTarget
  if target.classes.map Binary.binary != [outer,slip,fixed] then throw .differentClasses
  let innerSlip : InnerAttribute := ⟨slip,outer,18⟩
  let innerFixed : InnerAttribute := ⟨fixed,outer,26⟩
  for b in target.classes do
    let enclosing := b.binary == outer
    let isSlip := b.binary == slip
    if b.major != (if legacy then 52 else 61) || b.flags != (if enclosing then 49 else 48) then throw .differentTarget
    let expectedInner := if enclosing then [innerFixed,innerSlip] else if isSlip then [innerSlip] else [innerFixed]
    if b.inner != expectedInner then throw .differentMembership
    let name := if enclosing then "shade" else "stamp"
    if b.fields != [⟨name,2⟩] then throw .differentField
    if b.nestHosts != (if legacy || enclosing then [] else [outer]) ||
        b.nestMembers != (if !legacy && enclosing then [fixed,slip] else []) ||
        b.syntheticStaticMethods != (if legacy && enclosing then 1 else 0) then throw .differentLowering

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Observation := do
  (r.toHeader.check "witness-java-inner-class/1" source sr rr (some a.toApproval)).mapError .header
  if sr != "63df900380889b1d64bc26a4487d1e677fcc5f49cdf50ce25e3b7a6dd53461d2" then throw .differentSource
  if r.method.toSignature != ⟨"sample.ColourCard.Slip","colour",0⟩ || r.method.role != .ordinary ||
      r.fields != decls || !(r.fields.all (fun d => SourceByteSpan.identifier source d.site d.field)) ||
      r.readSite != 170 then throw .differentSymbols
  (r.toHeader.token source r.methodSite r.readSite "shade").mapError .header
  if !SourceDigest.isSha256 r.metadataReader || r.metadataReader != a.metadataReader then throw .differentReader
  if r.targets.map Target.release != [8,17] then throw .differentTarget
  let revisions := r.targets.flatMap fun t => t.classes.map Binary.revision
  if !(revisions.all SourceDigest.isSha256) || revisions != a.classRevisions then throw .differentClasses
  r.targets.forM Target.check
  let release ← CheckedInput.require .unknownTarget (r.targets.find? (fun t => t.release == a.release))
  let carrier ← CheckedInput.require .unknownCarrier (r.fields.find? (fun f => f.owner == a.carrier))
  let peer ← CheckedInput.require .unknownCarrier (release.classes.find? (fun b => b.binary == internal carrier.owner))
  let item ← CheckedInput.require .unknownItem (r.fields.find? (fun f => f.toField == a.item))
  let c ← CheckedInput.require .unknownClassification a.classification
  if c.item != item.toField || c.release != a.release || c.carrier != a.carrier then throw .differentClassification
  let kind := if !carrier.member then SourceKind.topLevel else if carrier.staticMember then .staticMember else .inner
  let owns := item.owner == carrier.owner && peer.fields.any (fun f => f.field == item.field)
  return ⟨kind,peer.inner.any (fun i => i.member == peer.binary),peer.flags % 2 == 0,owns,
    ← CheckedInput.require .unknownSensitivity c.sensitive, ← CheckedInput.require .unknownPrivacy c.intendedPrivate⟩

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning := Observation.finding
  decideMeaning _ := inferInstance

end CWE.InnerClass.Java
