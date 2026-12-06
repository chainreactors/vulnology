import Vulnology.Theories.Material
import Vulnology.CWE.XmlConstruction
import Vulnology.CWE.XmlLiteralFields
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput

namespace CWE.XMLConstruction.Source

open PythonSource.FunctionReceipt

structure Receipt extends Header where
  writerRevision : String
  elementRevision : String
  readerRevision : String
  readerVersion : String
  caption : String
  tone : String
  wire : String
  root : String
  attributes : List (String × String)
  text : String
  children : Nat
  deriving Lean.FromJson

structure Consumer where
  readerRevision : String
  readerVersion : String
  /-- This reader's approved projection is the document tree and its field
  values. Further interpretation of a literal requires a different review. -/
  treeAndFieldsOnly : Bool
  deriving Lean.FromJson

structure Input where
  caption : String
  tone : String
  external : Bool
  deriving Lean.FromJson

structure Review extends Approval where
  runtime : String
  writerRevision : String
  elementRevision : String
  consumer : Option Consumer
  input : Option Input
  deriving Lean.FromJson

inductive Error where
  | source (reason : PythonSource.FunctionReceipt.Error)
  | differentConstructor | unknownWriter | unknownConsumer | differentReader | unreviewedSemantics
  | unknownInputs | differentInputs | invalidCharacter | differentWire | differentTree | differentValues
  deriving DecidableEq

private def printable (v : String) : Bool :=
  v.utf8ByteSize ≤ 4096 && v.toList.all fun c => 32 ≤ c.toNat && c.toNat ≤ 126

private def checkTools (r : Receipt) (a : Review) : Except Error Unit := do
  if r.python_sha256 != a.runtime || !SourceDigest.isSha256 r.writerRevision || r.writerRevision != a.writerRevision ||
      !SourceDigest.isSha256 r.elementRevision || r.elementRevision != a.elementRevision then throw .unknownWriter
  let reader ← CheckedInput.require .unknownConsumer a.consumer
  if !SourceDigest.isSha256 r.readerRevision || r.readerRevision != reader.readerRevision ||
      r.readerVersion.isEmpty || r.readerVersion != reader.readerVersion then throw .differentReader
  if !reader.treeAndFieldsOnly then throw .unreviewedSemantics

def assessment : SourceInspection.Rule Receipt Review Error Assessment where
  inspect r src sr rr a := do
    (r.toHeader.check "witness-python-xml-construction/1" src sr rr a.toApproval).mapError Error.source
    if !r.toHeader.matchesStatements src ["elements","caption","tone"] [
        (some r.bodySite,"    ","card = elements.Element(\"card\", {\"tone\": tone})"),
        (none,"    ","card.text = caption"),
        (none,"    ","return elements.tostring(card, encoding=\"unicode\", short_empty_elements=False)")] then
      throw .differentConstructor
    checkTools r a
    let input ← CheckedInput.require .unknownInputs a.input
    if input.caption != r.caption || input.tone != r.tone then throw .differentInputs
    if !printable r.caption || !printable r.tone then throw .invalidCharacter
    if r.wire != Fields.wire r.caption r.tone then throw .differentWire
    let [(key,field)] := r.attributes | throw .differentTree
    if r.root != "card" || key != "tone" || r.children != 0 then throw .differentTree
    if r.text != input.caption || field != input.tone then throw .differentValues
    let reserved := fun (v : String) => v.toList.any (fun c => ['&','<','>','"','\''].contains c)
    let reference := Projection.mk ["card","@tone"] [input.caption,input.tone] []
    let actual := Projection.mk [r.root,"@" ++ key] [r.text,field] []
    return ⟨input.external,reserved r.caption || reserved r.tone,true,reference,actual,[.syntax,.content,.commands]⟩
  meaning e := XMLInjection e.model ()
  decideMeaning _ := inferInstance

end CWE.XMLConstruction.Source
