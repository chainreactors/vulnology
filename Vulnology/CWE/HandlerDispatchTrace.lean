import Vulnology.Theories.Material
import Vulnology.Theories.PythonSourceSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceJsonObservation

namespace CWE.HandlerDispatch

inductive Transform where | identity | lower | upper
  deriving DecidableEq, Lean.FromJson

structure Handler where
  name : String
  site : Nat
  argument : String
  operation : Transform
  deriving Lean.FromJson

def Transform.apply (op : Transform) (s : String) := match op with
  | .identity => s
  | .lower => String.mk (s.toList.map Char.toLower)
  | .upper => String.mk (s.toList.map Char.toUpper)

private def Handler.body (f : Handler) : String :=
  let suffix := match f.operation with | .identity => "" | .lower => ".lower()" | .upper => ".upper()"
  f.name ++ "(" ++ f.argument ++ "):return" ++ f.argument ++ suffix

structure Binding where
  kind : String
  keyStart : Nat
  keyEnd : Nat
  targetSite : Nat
  functionSite : Nat
  deriving Lean.FromJson

structure Sites where
  disabled : Nat
  lookup : Nat
  missing : Nat
  invoke : Nat
  deriving Lean.FromJson

structure Request where
  kind : String
  enabled : Bool
  text : String
  deriving Lean.FromJson, DecidableEq

structure DispatchTrace where
  format : String
  source_sha256 : String
  python_sha256 : String
  entry : String
  entrySite : Nat
  table : String
  tableSite : Nat
  functions : List Handler
  bindings : List Binding
  sites : Sites
  request : Request
  trace : List Nat
  deriving Lean.FromJson

structure Report extends DispatchTrace where
  observedReturn : Option (Option String)

/-- The replay explicitly emits JSON null for a stop. An omitted observation
must survive decoding so the assessment can report the missing evidence. -/
instance : Lean.FromJson Report where
  fromJson? json := do
    return ⟨← Lean.fromJson? json, ← SourceJson.observedField json "returned"⟩

structure Approval (Requirement : Type) where
  sourceRevision : String
  reportRevision : String
  interpreter : String
  entry : String
  request : Request
  requirement : Option Requirement
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReplay | differentInterpreter | differentEntry
  | differentRequest | invalidHandlers | invalidTable | invalidDispatcher | differentTrace
  | missingReturn | differentReturn | missingPolicy | unrelatedHandler | unrelatedPath
  deriving DecidableEq

open PythonSource (codeBetween codeToEnd)

private def checkHandlers (r : Report) (source : String) : Bool := Id.run do
  if r.functions.isEmpty || !(r.functions.map Handler.name).Nodup then return false
  let mut cursor := 0
  let mut body := ""
  for h in r.functions do
    if !codeBetween source cursor h.site (body ++ "def") || !SourceByteSpan.identifier source h.site h.name then
      return false
    cursor := h.site
    body := h.body
  return codeBetween source cursor r.tableSite body && SourceByteSpan.identifier source r.tableSite r.table

private def checkBindings (r : Report) (source : String) : Bool := Id.run do
  if !(r.bindings.map Binding.kind).Nodup then return false
  let mut cursor := r.tableSite + r.table.utf8ByteSize
  let mut separator := "={"
  for b in r.bindings do
    let some f := r.functions.find? (·.site == b.functionSite) | return false
    let some key := (SourceByteSpan.mk b.keyStart b.keyEnd).read source | return false
    if key != "\"" ++ b.kind ++ "\"" && key != "'" ++ b.kind ++ "'" then return false
    if !codeBetween source cursor b.keyStart separator || !codeBetween source b.keyEnd b.targetSite ":" ||
        !SourceByteSpan.identifier source b.targetSite f.name then return false
    cursor := b.targetSite + f.name.utf8ByteSize
    separator := ","
  if r.bindings.isEmpty then return codeBetween source cursor r.entrySite "={}def"
  return codeBetween source cursor r.entrySite "}def" || codeBetween source cursor r.entrySite ",}def"

private def checkRoute (r : Report) (source : String) : Bool :=
  let s := r.sites
  SourceByteSpan.identifier source r.entrySite r.entry &&
    codeBetween source r.entrySite s.disabled (r.entry ++ "(kind,enabled,text):ifnotenabled:") &&
    codeBetween source s.disabled s.lookup "returnNone" &&
    codeBetween source s.lookup s.missing ("handler=" ++ r.table ++ ".get(kind)ifhandlerisNone:") &&
    codeBetween source s.missing s.invoke "returnNone" &&
    codeToEnd source s.invoke "returnhandler(text)" &&
    ([s.disabled, s.missing, s.invoke].all fun site => SourceByteSpan.identifier source site "return") &&
    SourceByteSpan.identifier source s.lookup "handler"

def Sites.path (s : Sites) (enabled : Bool) (selected : Option Nat) :=
  if !enabled then [s.disabled] else
    match selected with | none => [s.lookup, s.missing] | some loc => [s.lookup, s.invoke, loc]

structure Observation where
  entrySite : Nat
  request : Request
  selected : Option Nat
  trace : List Nat

def inspect (r : Report) (source sr rr : String) (p : Approval P) : Except Error Observation := do
  if r.format != "witness-python-handler-dispatch/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || p.sourceRevision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || p.reportRevision != rr then throw .differentReplay
  if !SourceDigest.isSha256 p.interpreter || r.python_sha256 != p.interpreter then throw .differentInterpreter
  if r.entry != p.entry then throw .differentEntry
  if r.request != p.request || !r.request.text.toList.all (·.toNat < 128) then throw .differentRequest
  if !checkHandlers r source then throw .invalidHandlers
  if !checkBindings r source then throw .invalidTable
  if !checkRoute r source then throw .invalidDispatcher
  let binding := r.bindings.find? (·.kind == r.request.kind)
  let selected := binding.map Binding.functionSite
  if r.trace != r.sites.path r.request.enabled selected then throw .differentTrace
  let handler := selected.bind fun site => r.functions.find? (·.site == site)
  let returned := if r.request.enabled then handler.map (fun h => h.operation.apply r.request.text) else none
  let some observed := r.observedReturn | throw .missingReturn
  if observed != returned then throw .differentReturn
  return ⟨r.entrySite, r.request, selected, r.trace⟩

end CWE.HandlerDispatch
