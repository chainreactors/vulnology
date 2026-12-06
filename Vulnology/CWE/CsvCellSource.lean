import Vulnology.Theories.Material
import Vulnology.CWE.CsvFormulaCell
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.PythonIdentifier
import Vulnology.Theories.SourceInspectionRule

namespace CWE.CSVFormulaExport.Source

open PythonSource.FunctionReceipt

structure Cell where
  kind : String
  formula : Option String
  number : Option String
  display : String
  deriving Lean.FromJson, DecidableEq

structure Receipt extends Header where
  writeSite : Nat
  prefixed : Bool
  supplied : String
  csvText : String
  decoded : List (List String)
  filterOptions : String
  «calc» : String
  calc_sha256 : String
  cell : Cell
  deriving Lean.FromJson

structure Review extends Approval where
  readerRevision : String
  reader : String
  formulaImport : Option Bool
  value : String
  userProvided : Option Bool
  allowsFormula : Option Bool
  policy : String
  deriving Lean.FromJson

inductive Error where
  | source (cause : PythonSource.FunctionReceipt.Error)
  | unsupportedWriter | differentWriteSite | differentReader | unknownImport | differentImport
  | differentValue | differentFile | differentField | differentCell | unknownOrigin | unknownPolicy
  deriving DecidableEq

private def checkWriter (r : Receipt) (src : String) : Except Error Unit := do
  let [writer,input] := r.parameters | throw .unsupportedWriter
  if !(r.entry :: r.parameters).all PythonSource.identifier then throw .unsupportedWriter
  let left := "def " ++ r.entry ++ "(" ++ writer ++ ", " ++ input ++ "):\n    " ++ writer ++ "."
  let field := if r.prefixed then "\"'\" + " ++ input else input
  if src != left ++ "writerow([\"shelf\", " ++ field ++ "])\n" then throw .unsupportedWriter
  if r.writeSite != left.utf8ByteSize then throw .differentWriteSite

private def quoted (field : String) : String :=
  "\"" ++ String.mk (field.toList.flatMap fun c => if c = '"' then ['"', '"'] else [c]) ++ "\""

private def importOptions (on : Bool) :=
  "Text - txt - csv (StarCalc):44,34,76,1,,0,false,true,true,false,false,0," ++ (if on then "true" else "false")

private def observeCell (field : String) (on : Bool) (cell : Cell) : Except Error Kind := do
  if field = "=1+2" && on then
    if cell != ⟨"float", some "of:=1+2", some "3", "3"⟩ then throw .differentCell
    return .formula
  if field = "7" then
    if cell != ⟨"float", none, some "7", "7"⟩ then throw .differentCell
    return .number
  if cell != ⟨"string", none, none, field⟩ then throw .differentCell
  return .text

def rule : SourceInspection.Rule Receipt Review Error Observation where
  inspect r src sr rr a := do
    (r.toHeader.check "witness-python-csv-cell/1" src sr rr a.toApproval).mapError Error.source
    checkWriter r src
    if !SourceDigest.isSha256 r.calc_sha256 || r.calc_sha256 != a.readerRevision ||
       r.calc != a.reader || !"LibreOffice ".toList.isPrefixOf r.calc.toList then throw .differentReader
    let on ← CheckedInput.require .unknownImport a.formulaImport
    if r.filterOptions != importOptions on then throw .differentImport
    if a.value != r.supplied || !["apricot, \"small\"", "7", "=1+2"].contains r.supplied then throw .differentValue
    let field := (if r.prefixed then "'" else "") ++ r.supplied
    if r.csvText != quoted "shelf" ++ "," ++ quoted field ++ "\r\n" then throw .differentFile
    if r.decoded != [["shelf",field]] then throw .differentField
    let kind ← observeCell field on r.cell
    let origin ← CheckedInput.require .unknownOrigin a.userProvided
    let policy ← CheckedInput.require .unknownPolicy a.allowsFormula
    if a.policy.toList.all Char.isWhitespace then throw .unknownPolicy
    return ⟨r.csvText,1,1,kind,origin,policy⟩
  meaning e := ImproperNeutralizationOfFormulaElementsInCSV e.model ()
  decideMeaning _ := inferInstance

end CWE.CSVFormulaExport.Source
