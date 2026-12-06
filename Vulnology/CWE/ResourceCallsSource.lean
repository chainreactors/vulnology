import Vulnology.Theories.Material
import Vulnology.CWE.ResourceCallAssessment
import Vulnology.Theories.PythonSourceLayout
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedAssessment

namespace CWE.ResourceCallsSource

open ResourceTrace (Rule Evidence)

inductive Kind where
  | openStream | alias | close | finish | observe
  deriving DecidableEq

instance : Lean.FromJson Kind where
  fromJson? j := do
    let k : String ← Lean.fromJson? j
    match k with
    | "open" => return .openStream
    | "alias" => return .alias
    | "close" => return .close
    | "finish" => return .finish
    | "observe" => return .observe
    | _ => throw s!"unknown stream operation {k}"

structure Statement where
  kind : Kind
  name : String
  origin : Option String
  span : SourceByteSpan
  deriving Lean.FromJson

structure Event where
  site : Nat
  «instance» : Nat
  wasClosed : Option Bool
  closed : Bool
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  entrySite : Nat
  statements : List Statement
  events : List Event
  deriving Lean.FromJson

structure Approval where
  scope : SourcePolicy.Scope
  reportRevision : String
  site : Nat
  «instance» : Nat
  endSite : Option Nat
  releaseDue : Option Bool
  onceOnly : Option Bool
  correctSites : Option (List Nat) := none
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingInterpreter | missingApproval | differentSource | differentReport | differentScope
  | invalidInventory | invalidStatement (site : Nat) | unknownBinding (name : String)
  | wrongEvent (site : Nat) | wrongInstance (site : Nat) | wrongState (site : Nat) | extraEvents
  | unknownObservation | wrongObservation | unknownLifetimeEnd | wrongLifetimeEnd | unknownDeadline | unknownMultiplicity
  | unknownCorrectSites | unrelatedReleaseSite (site : Nat)
  deriving DecidableEq

private def compact (s : String) := String.mk (s.toList.filter (!·.isWhitespace))

private def localName (s : String) : Bool :=
  SourceByteSpan.identifier s 0 s && !["BytesIO", "observe", "finish", "__builtins__"].contains s

private def Statement.matches (s : Statement) (source : String) : Bool := Id.run do
  let some snippet := s.span.read source | return false
  if !localName s.name then return false
  let expected : Option String := match s.kind, s.origin with
    | .openStream, none => some (s.name ++ "=BytesIO()")
    | .alias, some origin => some (s.name ++ "=" ++ origin)
    | .finish, none => some ("finish(" ++ s.name ++ ")")
    | .observe, none => some ("observe(" ++ s.name ++ ")")
    | .close, none => some (s.name ++ ".close()")
    | _, _ => none
  return !snippet.toList.contains '\n' && some (compact snippet) == expected

private def Report.checkSource (r : Report) (source : String) : Except Error Unit := do
  let some first := r.statements.head? | throw .invalidInventory
  if r.statements.length > 48 || !localName r.entry || !SourceByteSpan.identifier source r.entrySite r.entry then
    throw .invalidInventory
  let some head := (SourceByteSpan.mk 0 r.entrySite).read source | throw .invalidInventory
  let some body := (SourceByteSpan.mk (r.entrySite + r.entry.utf8ByteSize) first.span.start_byte).read source
    | throw .invalidInventory
  if PythonSource.layout head != ("def", false) || PythonSource.layout body != ("():", false) then throw .invalidInventory
  let mut previous := first.span.start_byte
  for s in r.statements do
    let some gap := (SourceByteSpan.mk previous s.span.start_byte).read source | throw (.invalidStatement s.span.start_byte)
    if PythonSource.layout gap != ("", false) || !s.matches source then throw (.invalidStatement s.span.start_byte)
    previous := s.span.end_byte
  let some tail := (SourceByteSpan.mk previous source.utf8ByteSize).read source | throw .invalidInventory
  if !(PythonSource.layout tail).1.isEmpty then throw .invalidInventory

structure Observed where
  kind : Kind
  event : Event
  actual : kind ≠ .alias

private def Report.checkedEvents (r : Report) : Except Error (List Observed) := do
  let mut bindings : List (String × Nat) := []
  let mut closedIds : List Nat := []
  let mut nextId := 0
  let mut events := r.events
  let mut result := []
  for s in r.statements do
    let site := s.span.start_byte
    if alias : s.kind = .alias then
      let origin ← CheckedInput.require (.invalidStatement site) s.origin
      let id ← CheckedInput.require (.unknownBinding origin) (bindings.lookup origin)
      bindings := (s.name, id) :: bindings
    else
      let e :: rest := events | throw (.wrongEvent site)
      events := rest
      if e.site != site then throw (.wrongEvent site)
      if s.kind == .openStream then
        if e.instance != nextId then throw (.wrongInstance site)
        if e.wasClosed.isSome || e.closed then throw (.wrongState site)
        bindings := (s.name, nextId) :: bindings
        nextId := nextId + 1
      else
        let id ← CheckedInput.require (.unknownBinding s.name) (bindings.lookup s.name)
        if e.instance != id then throw (.wrongInstance site)
        let before := closedIds.contains id
        if e.wasClosed != some before || e.closed != (before || s.kind == .close) then throw (.wrongState site)
        if s.kind == .close then closedIds := id :: closedIds
      result := ⟨s.kind, e, alias⟩ :: result
  if !events.isEmpty then throw .extraEvents
  return result.reverse

private def Observed.record (endSite : Option Nat) (o : Observed) : ResourceTrace.Record :=
  let e := o.event
  match h : o.kind with
  | .openStream => .openHandle e.instance
  | .close => .closeHandle e.instance (e.wasClosed == some false && e.closed) e.closed
  | .finish => if endSite == some e.site then .endLifetime e.instance else .observe
  | .observe => .observe
  | .alias => False.elim (o.actual h)

private def policy (q : Rule) (a : Approval) (events : List Observed) (o : Observed) :
    Except Error (Option Nat × q.Policy) := do
  match q with
  | .missing =>
    if o.kind != .observe then throw .wrongObservation
    let ended ← CheckedInput.require .unknownLifetimeEnd a.endSite
    if !events.any (fun x => x.kind == .finish && x.event.site == ended && x.event.instance == a.instance) then
      throw .wrongLifetimeEnd
    return (some ended, ← CheckedInput.require .unknownDeadline a.releaseDue)
  | .improper =>
    if o.kind != .observe then throw .wrongObservation
    let due ← CheckedInput.require .unknownDeadline a.releaseDue
    let sites ← CheckedInput.require .unknownCorrectSites a.correctSites
    let moments ← sites.mapM fun site => do
      let idx ← CheckedInput.require (.unrelatedReleaseSite site) (events.findFinIdx? fun x => x.event.site == site)
      let release := events[idx]
      if release.kind != .close || release.event.instance != a.instance then throw (.unrelatedReleaseSite site)
      return idx.val
    return (none, ⟨due, moments⟩)
  | .single =>
    if o.kind != .close then throw .wrongObservation
    return (none, ← CheckedInput.require .unknownMultiplicity a.onceOnly)
  | .repeated =>
    if o.kind != .close then throw .wrongObservation
    return (none, ())

def inspect (q : Rule) (r : Report) (source sr rr : String) (approval : Option Approval) : Except Error (Evidence q) := do
  if r.format != "witness-python-resource-calls/1" then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .missingInterpreter
  let a ← CheckedInput.require .missingApproval approval
  if r.source_sha256 != sr || a.scope.revision != sr then throw .differentSource
  if a.reportRevision != rr then throw .differentReport
  if a.scope.language != "python" || a.scope.callable != r.entry then throw .differentScope
  r.checkSource source
  let events ← r.checkedEvents
  let idx ← CheckedInput.require .unknownObservation (events.findFinIdx? fun x => x.event.site == a.site)
  let o := events[idx]
  if o.event.instance != a.instance then throw (.wrongInstance a.site)
  let (ended, criterion) ← policy q a events o
  let records := events.map (Observed.record ended)
  return ⟨records, ⟨idx.val, by simp [records]⟩, a.instance, criterion⟩

def assess (q r source sr rr a) := (inspect q r source sr rr a).map (fun e => decide (q.meaning e))

theorem positive_iff (q r source sr rr a) : assess q r source sr rr a = .ok true ↔
    ∃ e, inspect q r source sr rr a = .ok e ∧ q.meaning e :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (q r source sr rr a) : assess q r source sr rr a = .ok false ↔
    ∃ e, inspect q r source sr rr a = .ok e ∧ ¬ q.meaning e :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (q r source sr rr a reason) : assess q r source sr rr a = .error reason ↔
    inspect q r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.ResourceCallsSource
