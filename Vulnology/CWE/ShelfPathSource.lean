import Vulnology.Theories.Material
import Vulnology.CWE.UnquotedSearchPath
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.PythonIdentifier
import Vulnology.Theories.SourceTextFields
import Vulnology.Theories.SourceInspectionRule

namespace CWE.SearchPathSyntax.Shelves

open PythonSource.FunctionReceipt

structure Run where
  result : Option String
  reads : List (String × String)
  deriving DecidableEq, Lean.FromJson

structure Receipt extends Header where
  layout : String
  separator : String
  parser : String
  parserSite : Nat
  lookupSite : Nat
  literalSite : Nat
  empty : Run
  published : Run
  deriving Lean.FromJson

structure Review extends Approval where
  grammar : String
  intended : Option (List String)
  reference : String
  deriving Lean.FromJson

inductive Error where
  | function (cause : PythonSource.FunctionReceipt.Error)
  | differentGrammar | unknownPath | unsupportedField | differentLayout
  | unsupportedBody | differentSite | differentSearch
  deriving DecidableEq

private def nameChar (c : Char) : Bool :=
  c.isAlphanum && c.toNat < 128 || [' ', '/', '_', '-', ';'].contains c

private def Receipt.checkSource (r : Receipt) (src : String) : Except Error Unit := do
  let [parser,lookup] := r.parameters | throw .unsupportedBody
  if !(r.entry :: r.parameters).all PythonSource.identifier ||
      r.parameters.any (fun n => ["row","shelf","card"].contains n) then throw .unsupportedBody
  let start := "def " ++ r.entry ++ "(" ++ parser ++ ", " ++ lookup ++ "):\n    for row in "
  let call := start ++ parser ++ "(["
  let literal := "'" ++ r.layout ++ "'"
  let read := call ++ literal ++ "], delimiter='" ++ r.separator ++ "', strict=True):\n" ++
    "        for shelf in row:\n            card = "
  if src != read ++ lookup ++ "(shelf, 'folio')\n            if card is not None:\n" ++
      "                return card\n    return None\n" then throw .unsupportedBody
  if r.parserSite != start.utf8ByteSize || r.literalSite != call.utf8ByteSize ||
     r.lookupSite != read.utf8ByteSize then throw .differentSite

/-- Match the independently intended fields against the complete wire spelling.
Only canonical bare fields and whole double-quoted fields are supported. -/
private def fields (sep : Char) : List String → List Char → Except Error (List (Element String))
  | [], wire => if wire.isEmpty then .ok [] else .error .differentLayout
  | value :: tail, wire => do
    if value.isEmpty || !value.toList.all nameChar then throw .unsupportedField
    let quoted := wire.head? == some '"'
    let spelling := if quoted then ['"'] ++ value.toList ++ ['"'] else value.toList
    let token := spelling ++ (if tail.isEmpty then [] else [sep])
    if !token.isPrefixOf wire then throw .differentLayout
    let sites := if quoted then [] else value.toList.zipIdx.filterMap fun (c,i) => if c == sep then some i else none
    let effective := if quoted then [value] else (SourceTextFields.split (· == sep) value.toList).map String.mk
    return ⟨value,quoted,sites,effective⟩ :: (← fields sep tail (wire.drop token.length))

private def readTerms (names : List String) := names.map fun shelf => (shelf,"folio")

private def firstPublished : List String → List String
  | [] => []
  | shelf :: tail => shelf :: (if shelf = "plates" then [] else firstPublished tail)

structure Evidence where
  fields : List (Element String)
  searched : List String

def Evidence.search (e : Evidence) : SearchOrder Unit Unit String := ⟨fun _ _ => some e.searched⟩

def rule : SourceInspection.Rule Receipt Review Error Evidence where
  inspect r src sr rr a := do
    (r.toHeader.check "witness-python-shelf-path/1" src sr rr a.toApproval).mapError Error.function
    r.checkSource src
    if r.parser != "python.csv.reader" || a.grammar != "python.csv.reader/strict-single-row" ||
        ![" ",";"].contains r.separator then throw .differentGrammar
    let intended ← CheckedInput.require .unknownPath a.intended
    if intended.isEmpty || a.reference.toList.all Char.isWhitespace then throw .unknownPath
    let [sep] := r.separator.toList | throw .differentGrammar
    let described ← fields sep intended r.layout.toList
    let path := order described
    let result := if path.contains "plates" then some "card" else none
    if r.empty != ⟨none,readTerms path⟩ || r.published != ⟨result,readTerms (firstPublished path)⟩ then
      throw .differentSearch
    return ⟨described,r.empty.reads.map Prod.fst⟩
  meaning e := UnquotedSearchPathOrElement e.search () () e.fields
  decideMeaning _ := inferInstance

end CWE.SearchPathSyntax.Shelves
