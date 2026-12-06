import Vulnology.Theories.Material
import Vulnology.CWE.CalendarFormat
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.PythonIdentifier
import Vulnology.Theories.SourceInspectionRule

namespace CWE.FormatOperand.Calendar.Source

open PythonSource.FunctionReceipt

structure Call where
  format : String
  date : List Int
  rendered : String
  deriving Lean.FromJson, DecidableEq

structure Receipt extends Header where
  route : String
  callee : String
  callSite : Nat
  formatSpan : SourceByteSpan
  dateSite : Nat
  style : String
  date : List Int
  enabled : Bool
  trace : List Nat
  calls : List Call
  result : String
  deriving Lean.FromJson

structure Review extends Approval where
  callee : String
  styleParameter : String
  dateParameter : String
  styleOrigin : Option String
  dateOrigin : Option String
  style : Option String
  publication : Option Bool
  reference : String
  deriving Lean.FromJson

inductive Error where
  | source (cause : PythonSource.FunctionReceipt.Error)
  | unsupportedBody | differentSite | differentCallee | differentBinding
  | unknownContext | differentContext | unknownOrigin | unsupportedOrigin | differentInvocation
  deriving DecidableEq

inductive Route where | incoming | literal | selection

private def iso := "%Y-%m-%d"
private def regional := "%d/%m/%Y"
private def publicDate : List Int := [2004,2,29,0,0,0,6,60,-1]

private def Route.operand (route : Route) (style : String) := match route with
  | .incoming => style
  | .literal => "\"" ++ iso ++ "\""
  | .selection => "\"" ++ regional ++ "\" if " ++ style ++ " == \"" ++ regional ++ "\" else \"" ++ iso ++ "\""

private def sourceRoute (r : Receipt) (a : Review) (src : String) : Except Error Route := do
  let [render,style,day,flag] := r.parameters | throw .unsupportedBody
  if !(r.entry :: r.parameters).all PythonSource.identifier then throw .unsupportedBody
  if a.styleParameter != style || a.dateParameter != day then throw .differentBinding
  let route ← match r.route with
    | "parameter" => pure Route.incoming
    | "literal" => pure Route.literal
    | "selection" => pure Route.selection
    | _ => throw .unsupportedBody
  let start := "def " ++ r.entry ++ "(" ++ String.intercalate ", " r.parameters ++ "):\n    if " ++ flag ++ ":\n        return "
  let prefixText := start ++ render ++ "("
  let operand := route.operand style
  let ending := prefixText ++ operand
  if src != ending ++ ", " ++ day ++ ")\n    return \"unprinted\"\n" then throw .unsupportedBody
  if r.callSite != start.utf8ByteSize || r.formatSpan != ⟨prefixText.utf8ByteSize,ending.utf8ByteSize⟩ ||
        r.dateSite != ending.utf8ByteSize + 2 then throw .differentSite
  return route

private def origin : Option String → Except Error (Option Origin)
  | none => .ok none
  | some "request" => .ok (some .request)
  | some "managed-external-catalogue" => .ok (some .managedCatalogue)
  | some "product" => .ok (some .product)
  | some _ => .error .unsupportedOrigin

def rule : SourceInspection.Rule Receipt Review Error Observation where
  inspect r src sr rr a := do
    (r.toHeader.check "witness-python-date-format/1" src sr rr a.toApproval).mapError Error.source
    let route ← sourceRoute r a src
    if r.callee != "time.strftime" || a.callee != r.callee then throw .differentCallee
    let style ← CheckedInput.require .unknownContext a.style
    let enabled ← CheckedInput.require .unknownContext a.publication
    if a.reference.toList.all Char.isWhitespace then throw .unknownContext
    if r.date != publicDate || ![iso,regional].contains style || style != r.style || enabled != r.enabled then throw .differentContext
    let styleSource ← origin a.styleOrigin
    let dataSource ← origin a.dateOrigin
    if !enabled then
      if r.calls != [] || r.trace != [] || r.result != "unprinted" then throw .differentInvocation
      return ⟨none,r.result⟩
    let (pattern,source) ← match route with
      | .incoming => do pure (style, ← CheckedInput.require .unknownOrigin styleSource)
      | .literal => pure (iso, Origin.product)
      | .selection => pure (if style = regional then regional else iso, Origin.product)
    let rendered := if pattern = regional then "29/02/2004" else "2004-02-29"
    if r.trace != [r.callSite] || r.calls != [⟨pattern,publicDate,rendered⟩] || r.result != rendered then throw .differentInvocation
    return ⟨some ⟨.strftime,⟨.text pattern,some source⟩,⟨.day publicDate,dataSource⟩⟩,r.result⟩
  meaning := Observation.violation
  decideMeaning _ := inferInstance

end CWE.FormatOperand.Calendar.Source
