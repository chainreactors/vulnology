import Vulnology.Theories.Material
import Vulnology.CWE.PrototypeAttributeUpdate
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput

namespace CWE.PrototypeAttributeUpdate.Palette

abbrev Fields := List (String × String)

structure Trial where
  name : String
  fields : Fields
  before : Fields
  after : Fields
  own : Fields
  distinct : Bool
  immediate : Bool
  root : Bool
  frozen : Bool
  protectedBase : Bool
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  nodeRevision : String
  driverRevision : String
  node : String
  allocation : SourceByteSpan
  write : SourceByteSpan
  trials : List Trial
  deriving Lean.FromJson

structure Material where
  receipt : Report
  driver : String
  driverRevision : String

inductive Owner where | receiver | template
  deriving Lean.FromJson, DecidableEq

structure Review where
  sourceRevision : String
  reportRevision : String
  projectRevision : String
  runtimeRevision : String
  scope : String
  trial : String
  field : String
  owner : Option Owner
  upstream : Option Bool
  permitted : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongSite | wrongReport | wrongDriver | wrongRuntime | wrongScope
  | unknownTrial | wrongInputs | wrongIdentity | unprotectedTemplate | changedTemplate | wrongProperties
  | unknownField | unknownOwner | unknownOrigin | unknownPolicy
  deriving DecidableEq

structure Evidence where
  input : Fields
  own : Fields
  field : String
  owner : Owner
  upstream : Bool
  permitted : Bool

/-- In this checked data-property update the receiver owns every defined slot;
the template is its distinct, frozen, null-rooted prototype. -/
def Evidence.model (e : Evidence) : PrototypeAttributeUpdate Owner String (Owner × String) where
  update := ⟨e.upstream = true, fun obj f => obj = .receiver ∧ f ∈ e.input.map Prod.fst,
    fun obj f loc => obj = .receiver ∧ f ∈ e.own.map Prod.fst ∧ loc = (.receiver,f)⟩
  access := let policy : AccessControl (Owner × String) :=
              ⟨fun loc => loc = (e.owner,e.field), fun _ => e.permitted = true, fun _ => True,
               fun loc => loc.1 = .receiver ∧ loc.2 ∈ e.own.map Prod.fst⟩
            ⟨⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩,policy⟩
  ancestor obj parent := obj = .receiver ∧ parent = .template
  owns obj loc := obj = loc.1

theorem Evidence.confined (e : Evidence) :
    ¬ ImproperlyControlledModificationOfObjectPrototypeAttributes e.model .receiver (e.owner,e.field) := by
  rintro ⟨_, ⟨_, _, ⟨_, _, bound⟩, p, other, _, owns⟩, _⟩
  exact other (owns.trans (congrArg Prod.fst bound))

def inspect (m : Material) (source sr rr : String) (a : Review) : Except Error Evidence := do
  let r := m.receipt
  if r.format != "witness-palette-properties/1" || source.isEmpty || !SourceDigest.isSha256 sr ||
      sr != a.sourceRevision || sr != r.source_sha256 then throw .wrongSource
  if r.allocation.end_byte > r.write.start_byte ||
      r.allocation.read source != some "const item = Object.create(template);" ||
      r.write.read source != some "Object.defineProperty(item, field, { value, enumerable: true, configurable: true });" then
    throw .wrongSite
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if m.driver.isEmpty || !SourceDigest.isSha256 m.driverRevision || m.driverRevision != a.projectRevision ||
      m.driverRevision != r.driverRevision then throw .wrongDriver
  if r.node != "v26.8.2" || !SourceDigest.isSha256 r.nodeRevision || r.nodeRevision != a.runtimeRevision then
    throw .wrongRuntime
  if a.scope != "ordinary-frozen-template" then throw .wrongScope
  let plans : List (String × Fields) := [("shadow",[("tone","blue")]),("two",[("tone","blue"),("label","sky")]),
    ("filtered",[("note","draft")]),("repeated",[("tone","blue"),("tone","green")])]
  if r.trials.map (fun t => (t.name,t.fields)) != plans then throw .wrongInputs
  let t ← CheckedInput.lookupUnique .unknownTrial .wrongInputs a.trial (r.trials.map fun t => (t.name,t))
  if !(t.distinct && t.immediate && t.root) then throw .wrongIdentity
  if !(t.frozen && t.protectedBase) then throw .unprotectedTemplate
  if t.before != [("tone","gray"),("label","sample")] || t.after != t.before then throw .changedTemplate
  let mut own : Fields := []
  for (field,value) in t.fields do
    if field == "tone" || field == "label" then
      if (own.map Prod.fst).contains field then
        own := own.map fun pair => if pair.1 == field then (field,value) else pair
      else own := own ++ [(field,value)]
  if t.own != own then throw .wrongProperties
  if !(t.fields.map Prod.fst).contains a.field then throw .unknownField
  return ⟨t.fields,own,a.field,← CheckedInput.require .unknownOwner a.owner,
    ← CheckedInput.require .unknownOrigin a.upstream,← CheckedInput.require .unknownPolicy a.permitted⟩

def rule : SourceInspection.Rule Material Review Error Evidence where
  inspect := inspect
  meaning e := ImproperlyControlledModificationOfObjectPrototypeAttributes e.model .receiver (e.owner,e.field)
  decideMeaning e := isFalse e.confined

end CWE.PrototypeAttributeUpdate.Palette
