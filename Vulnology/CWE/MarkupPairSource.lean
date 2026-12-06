import Vulnology.Theories.Material
import Vulnology.CWE.CaptionEquivalence
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.PythonIdentifier
import Vulnology.Theories.SourceInspectionRule

namespace CWE.EquivalentElements.Captions.Source

open PythonSource.FunctionReceipt

structure Token where
  type : String
  content : String
  markup : String
  deriving Lean.FromJson, DecidableEq

structure Trace where
  input : String
  output : String
  before : List Token
  after : List Token
  deriving Lean.FromJson

structure Receipt extends Header where
  markers : List String
  reader : String
  markdown : String
  node : String
  markdown_sha256 : String
  node_sha256 : String
  pairs : List Trace
  deriving Lean.FromJson

structure Review extends Approval where
  reader : Option String
  readerRevision : String
  readerEdition : String
  nodeRevision : String
  inputs : Option (List String)
  literalRequired : Option (List Bool)
  userSupplied : List (Option Bool)
  reference : String
  deriving Lean.FromJson

inductive Error where
  | source (cause : PythonSource.FunctionReceipt.Error)
  | unsupportedBody | unknownReader | differentReader | unknownInputs | differentInputs | unknownPolicy
  | incompleteProvenance | differentOutput | differentInterpretation
  deriving DecidableEq

private def checkSource (r : Receipt) (src : String) : Except Error Unit := do
  let [value] := r.parameters | throw .unsupportedBody
  if !(r.entry :: r.parameters).all PythonSource.identifier ||
      ![[], ["*"], ["_"], ["*","_"]].contains r.markers then throw .unsupportedBody
  let suffix := String.join (r.markers.map fun m => ".replace(\"" ++ m ++ "\", \"\\\\" ++ m ++ "\")")
  if src != "def " ++ r.entry ++ "(" ++ value ++ "):\n    return " ++ value ++ suffix ++ "\n" then throw .unsupportedBody

private def shape : String → Option (String × String × Face)
  | "**leaf**" => some ("**","*",.strong)
  | "__leaf__" => some ("__","_",.strong)
  | "_leaf_" => some ("_","_",.emphasis)
  | _ => none

private def presentation (input mark glyph : String) (style : Face) (active escaped : Bool) :
    List Token × Option Face × String :=
  if escaped then ([⟨"text",input,"\\" ++ glyph⟩],none,input)
  else if !active then ([⟨"text",input,""⟩],none,input)
  else
    let tag := match style with | .strong => "strong" | .emphasis => "em"
    ([⟨tag ++ "_open","",mark⟩, ⟨"text","leaf",""⟩, ⟨tag ++ "_close","",mark⟩],some style,"leaf")

private def interpret (trace : Trace) (intended : String) (active required : Bool) (origin : Option Bool)
    (escapedMarkers : List String) : Except Error Caption := do
  if trace.input != intended then throw .differentInputs
  let (mark,glyph,style) ← CheckedInput.require .differentInputs (shape intended)
  let escaped := escapedMarkers.contains glyph
  let output := String.mk (intended.toList.flatMap fun c => if escapedMarkers.contains (String.singleton c) then ['\\',c] else [c])
  if trace.output != output then throw .differentOutput
  let (before,baseline,_) := presentation intended mark glyph style active false
  let (after,effect,visible) := presentation intended mark glyph style active escaped
  if trace.before != before || trace.after != after then throw .differentInterpretation
  return ⟨intended,baseline,output,effect,visible,required,origin⟩

def rule : SourceInspection.Rule Receipt Review Error Pair where
  inspect r src sr rr a := do
    (r.toHeader.check "witness-python-markup-pair/1" src sr rr a.toApproval).mapError Error.source
    checkSource r src
    let mode ← CheckedInput.require .unknownReader a.reader
    if !["commonmark","literal"].contains mode || r.reader != mode || !SourceDigest.isSha256 r.markdown_sha256 ||
        r.markdown_sha256 != a.readerRevision || r.markdown != a.readerEdition ||
        !"markdown-it ".toList.isPrefixOf r.markdown.toList || r.node.isEmpty || !SourceDigest.isSha256 r.node_sha256 ||
        r.node_sha256 != a.nodeRevision then throw .differentReader
    let some [first,second] := a.inputs | throw .unknownInputs
    let [left,right] := r.pairs | throw .differentInputs
    let some [leftPolicy,rightPolicy] := a.literalRequired | throw .unknownPolicy
    if a.reference.toList.all Char.isWhitespace then throw .unknownPolicy
    let [leftOrigin,rightOrigin] := a.userSupplied | throw .incompleteProvenance
    let active := mode = "commonmark"
    return ⟨← interpret left first active leftPolicy leftOrigin r.markers,
            ← interpret right second active rightPolicy rightOrigin r.markers⟩
  meaning := Pair.violation
  decideMeaning _ := inferInstance

end CWE.EquivalentElements.Captions.Source
