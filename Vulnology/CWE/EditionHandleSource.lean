import Vulnology.Theories.Material
import Vulnology.CWE.HandleReference
import Vulnology.CWE.HandleCount
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput

namespace CWE.EditionHandles

inductive Actor where | editor | reader deriving DecidableEq, Lean.FromJson
inductive Action where | acquire | release deriving DecidableEq, Lean.FromJson

structure AcquisitionSites where
  lookup : Nat
  limit : Nat
  «open» : Nat
  keep : Nat
  done : Nat
  deny : Nat
  deriving Lean.FromJson

structure ReleaseSites where
  lookup : Nat
  owns : Nat
  close : Nat
  remove : Nat
  done : Nat
  deny : Nat
  deriving Lean.FromJson

structure Event where
  action : Action
  owner : Actor
  selected : Option Nat
  before : List (List Nat)
  trace : List Nat
  after : List (List Nat)
  live : List Nat
  fromTable : Option Bool
  closed : Option Bool
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  entry : String
  owners : List Actor
  limit : Nat
  acquireSites : AcquisitionSites
  releaseSites : ReleaseSites
  events : List Event
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  interpreter : String
  owner : Option Actor
  generation : Option Nat
  acquisition : Option Nat
  release : Option Nat
  actorLimit : Option Nat
  scheduling : Option String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentRuntime | differentSite | differentDomain
  | differentSchedule | differentTable | differentGuard | differentOpening | differentRelease | differentKernelLiveSet
  | missingSelection | differentSelectedOpening | differentSelectedRelease | missingPolicy
  deriving DecidableEq

private structure State where
  editor : List Nat := []
  reader : List Nat := []
  next : Nat := 0

private def State.owned (s : State) : Actor → List Nat | .editor => s.editor | .reader => s.reader
private def State.set (s : State) (actor : Actor) (entries : List Nat) := match actor with
  | .editor => {s with editor := entries}
  | .reader => {s with reader := entries}

private def layout (r : Report) (source : String) :=
  let a := r.acquireSites
  let b := r.releaseSites
  decide ([a.lookup,a.limit,a.deny,a.open,a.keep,a.done,b.lookup,b.owns,b.deny,b.close,b.remove,b.done].Pairwise (· < ·)) &&
  [(a.lookup,"handles = slots[owner]"),(a.limit,"if len(handles) >= limit:"),(a.deny,"return None"),
   (a.open,"handle = open_edition()"),(a.keep,"handles.append(handle)"),(a.done,"return handle"),
   (b.lookup,"handles = slots[owner]"),(b.owns,"if handle not in handles:"),(b.deny,"return False"),
   (b.close,"handle.close()"),(b.remove,"handles.remove(handle)"),(b.done,"return True")].all fun (site,text) =>
      (SourceByteSpan.mk site (site + text.utf8ByteSize)).read source == some text

private def observe (r : Report) (state : State) (e : Event) : Except Error State := do
  if e.before != [state.editor,state.reader] then throw .differentTable
  let owned := state.owned e.owner
  let after ← match e.action with
    | .acquire => do
      let a := r.acquireSites
      if e.fromTable.isSome || e.closed.isSome then throw .differentOpening
      if owned.length ≥ r.limit then
        if e.trace != [a.lookup,a.limit,a.deny] || e.selected.isSome then throw .differentGuard
        pure state
      else
        if e.trace != [a.lookup,a.limit,a.open,a.keep,a.done] || e.selected != some state.next then throw .differentOpening
        pure {(state.set e.owner (owned ++ [state.next])) with next := state.next + 1}
    | .release => do
      let b := r.releaseSites
      let gen ← CheckedInput.require .differentRelease e.selected
      let found := owned.contains gen
      if e.fromTable != some found || e.closed != some found then throw .differentRelease
      if found then
        if e.trace != [b.lookup,b.owns,b.close,b.remove,b.done] then throw .differentRelease
        pure (state.set e.owner (owned.erase gen))
      else
        if e.trace != [b.lookup,b.owns,b.deny] then throw .differentRelease
        pure state
  if e.after != [after.editor,after.reader] then throw .differentTable
  let live := (List.range after.next).filter fun n => after.editor.contains n || after.reader.contains n
  if e.live != live then throw .differentKernelLiveSet
  return after

structure Opening where
  generation : Nat
  actualCap : Nat
  owner : Actor
  acquisition : Nat

private def selected (r : Report) (source sr rr : String) (a : Review) : Except Error Opening := do
  if r.format != "witness-python-edition-handles/1" then throw .wrongFormat
  if sr != "79d0d0cab37e928e07e93d9c8dca90a1c4cb993cbd11292943b7c788997cc02b" || r.source_sha256 != sr ||
      a.scope != ⟨"python",sr,"acquire"⟩ || r.entry != a.scope.callable then throw .differentSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .differentReport
  if !SourceDigest.isSha256 r.python_sha256 || a.interpreter != r.python_sha256 then throw .differentRuntime
  if !layout r source then throw .differentSite
  if r.owners != [.editor,.reader] || r.limit != 1 || a.scheduling != some "serial-actor-registry" then throw .differentDomain
  let schedule : List (Action × Actor) := [(.acquire,.editor),(.acquire,.editor),(.acquire,.reader),(.release,.reader),
    (.release,.editor),(.acquire,.editor),(.release,.reader),(.release,.editor)]
  if r.events.map (fun e => (e.action,e.owner)) != schedule then throw .differentSchedule
  let final ← r.events.foldlM (observe r) {}
  if !final.editor.isEmpty || !final.reader.isEmpty || final.next != 3 then throw .differentSchedule
  let owner ← CheckedInput.require .missingSelection a.owner
  let gen ← CheckedInput.require .missingSelection a.generation
  let acquire ← CheckedInput.require .missingSelection a.acquisition
  let opened ← CheckedInput.require .differentSelectedOpening r.events[acquire]?
  if opened.action != .acquire || opened.owner != owner || opened.selected != some gen then throw .differentSelectedOpening
  return ⟨gen,r.limit,owner,acquire⟩

structure Released where
  opening : Opening
  close : Event

def Released.window (e : Released) (restored : Bool) : HandleReference.Window :=
  ⟨e.opening.generation,.openHandle e.opening.generation,e.close.fromTable == some true,e.close.closed == some true,restored⟩

/-- A completed close on the table's exact object excludes a missing-reference
finding for either outcome of the separate hypothetical restoration experiment. -/
def referenceRule : SourceInspection.Rule Report Review Error Released where
  inspect r src sr rr a := do
    let opening ← selected r src sr rr a
    let close ← CheckedInput.require .missingSelection a.release
    let released ← CheckedInput.require .differentSelectedRelease r.events[close]?
    if close ≤ opening.acquisition || released.action != .release || released.owner != opening.owner ||
        released.selected != some opening.generation || released.closed != some true || released.fromTable != some true then
      throw .differentSelectedRelease
    return ⟨opening,released⟩
  meaning e := (e.window true).missing ∨ (e.window false).missing
  decideMeaning _ := inferInstance

structure Count where
  actual : Nat
  required : Nat

def Count.gate (e : Count) : HandleCount.Gate := ⟨true,true,some e.actual,e.required⟩

def countRule : SourceInspection.Rule Report Review Error Count where
  inspect r src sr rr a := do
    let e ← selected r src sr rr a
    let intended ← CheckedInput.require .missingPolicy a.actorLimit
    return ⟨e.actualCap,intended⟩
  meaning e := e.gate.unrestricted
  decideMeaning _ := isFalse (HandleCount.Gate.finite_cap rfl)

end CWE.EditionHandles
