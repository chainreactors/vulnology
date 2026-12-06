import Vulnology.Theories.Material
import Vulnology.CWE.SensitiveMemoryLock
import Vulnology.Theories.ClangReturnCall
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceInspectionRule
import Vulnology.CWE.BufferSourceIdentity

namespace CWE.MemoryLock.C

structure Build where
  compiler : String
  headers : List String
  observer : String
  binary : String
  deriving DecidableEq, Lean.FromJson

structure Writer where
  function : String
  site : Nat
  parameter : Nat
  operand : Nat
  value : Nat
  deriving DecidableEq, Lean.FromJson

structure Operand where
  «when» : String
  operation : String
  object : String
  offset : Nat
  length : Nat
  deriving DecidableEq, Lean.FromJson

structure Call extends Operand where
  result : Int
  error : Nat
  deriving Lean.FromJson

structure Snapshot where
  «when» : String
  wires : List Nat
  deriving Lean.FromJson

structure Store where
  offset : Nat
  length : Nat
  marker : Nat
  deriving DecidableEq, Lean.FromJson

structure Trial where
  generation : Nat
  pageSize : Nat
  storage : Store
  calls : List Call
  snapshots : List Snapshot
  deriving Lean.FromJson

structure Report extends Build where
  format : String
  source_sha256 : String
  calls : List ClangSource.ReturnCall
  writer : Writer
  trials : List Trial
  deriving Lean.FromJson

structure Mark extends Store where
  buffer : BufferSource.Identity
  sensitive : Option Bool
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  build : Build
  generation : Nat
  pageSize : Nat
  mark : Option Mark
  deriving Lean.FromJson

inductive Error where
  | source | report | build | calls | writer | inventory | unknownTrial | pageSize | storage
  | unknownMark | wrongBuffer (reason : BufferSource.Mismatch) | differentMark | unknownSensitivity
  | observations | operation | result | wiring
  deriving DecidableEq

private def lockCall (phase op obj : String) (offset length : Nat) : Operand :=
  ⟨phase,op,obj,offset,length⟩

private def plan (generation page : Nat) : Except Error (List Operand × List Operand) := do
  let first := lockCall "before" "pin" "edition" 0 1
  let both := lockCall "before" "pin" "edition" 0 (2*page)
  match generation with
  | 0 => return ([],[])
  | 1 | 2 => return ([first],[])
  | 3 | 8 => return ([both],[])
  | 4 => return ([both,lockCall "before" "unpin" "edition" 0 (2*page)],[])
  | 5 => return ([both],[lockCall "during" "unpin" "edition" page page])
  | 6 => return ([lockCall "before" "pin" "spare" 0 page],[])
  | 7 => return ([],[lockCall "during" "pin" "edition" 0 (2*page)])
  | _ => throw .unknownTrial

/-- A successful call affects every intersected page in its identified
allocation. The third page belongs to a different live mapping. -/
private def applyCalls (calls : List Call) (page : Nat) (initial : List Bool) : List Bool :=
  calls.foldl (fun state c => state.zipIdx.map fun (was,i) =>
    let obj := if i == 2 then "spare" else "edition"
    let start := if i == 2 then 0 else i*page
    let meets := c.offset < start+page && start < c.offset+c.length
    if c.result == 0 && c.object == obj && meets then c.operation == "pin" else was) initial

private def Snapshot.matches (s : Snapshot) (phase : String) (expected : List Bool) : Bool :=
  s.when == phase && s.wires.map (fun n => decide (n > 0)) == expected

private def Trial.pages (t : Trial) : Except Error (List (Option Bool)) := do
  let page := t.pageSize
  let (before,during) ← plan t.generation page
  let [initial,stored,retained,cleanup] := t.snapshots | throw .observations
  let first := t.calls.take before.length
  let middle := (t.calls.drop before.length).take during.length
  let rest := t.calls.drop (before.length+during.length)
  if first.map Call.toOperand != before || middle.map Call.toOperand != during then throw .operation
  for c in t.calls do
    let failed := t.generation == 8 && c.when == "before"
    if failed then
      if c.result != -1 || c.error == 0 then throw .result
    else if c.result != 0 || c.error != 0 then throw .result
  let empty := [false,false,false]
  let held := applyCalls first page empty
  let later := applyCalls middle page held
  let release := later.zipIdx.filterMap fun (b,i) =>
    if b then some (lockCall "cleanup" "unpin" (if i == 2 then "spare" else "edition")
      (if i == 2 then 0 else i*page) page) else none
  if rest.map Call.toOperand != release then throw .operation
  if !initial.matches "initial" empty || !stored.matches "stored" held ||
      !retained.matches "retained" later || !cleanup.matches "cleanup" empty then throw .wiring
  let touched := [0,1].filter fun i => i*page < t.storage.offset + t.storage.length && t.storage.offset < (i+1)*page
  return [stored,retained].flatMap (fun s => touched.map fun i => s.wires[i]?.map (fun n => decide (n > 0)))

def rule : SourceInspection.Rule Report Review Error Assessment where
  inspect r src sr rr a := do
    if r.format != "witness-c-memory-lock/1" || r.source_sha256 != sr ||
        sr != "137ad9d472ae149af1dd6253960607123f3e84d289d1298e220bd6c89a0dabb4" ||
        a.scope != ⟨"c",sr,"edition_mark"⟩ then throw .source
    if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .report
    if r.toBuild != a.build || r.headers.length != 3 || !(r.compiler::r.observer::r.binary::r.headers).all SourceDigest.isSha256
      then throw .build
    let [pin,unpin] := r.calls | throw .calls
    let sig := "int (const void *, size_t)"
    if pin != ⟨"edition_pin",27,"mlock",sig,88,[51,67],[94,103]⟩ ||
        unpin != ⟨"edition_unpin",119,"munlock",sig,182,[145,161],[190,199]⟩ ||
        !r.calls.all (·.bound src ["address","length"]) then throw .calls
    if r.writer != ⟨"edition_mark",216,244,255,260⟩ || !SourceByteSpan.identifier src r.writer.site r.writer.function ||
        !SourceByteSpan.identifier src r.writer.parameter "at" || !SourceByteSpan.identifier src r.writer.operand "at" ||
        (SourceByteSpan.mk r.writer.value (r.writer.value+2)).read src != some "65" then throw .writer
    if r.trials.map Trial.generation != List.range 9 then throw .inventory
    let t ← CheckedInput.require .unknownTrial (r.trials.find? (fun t => t.generation == a.generation))
    if t.pageSize < 2 || t.pageSize > 65536 || t.pageSize != a.pageSize then throw .pageSize
    if t.storage != ⟨t.pageSize-1,if t.generation == 2 then 1 else 2,65⟩ then throw .storage
    let mark ← CheckedInput.require .unknownMark a.mark
    (BufferSource.sameBuffer ⟨"edition",t.generation⟩ mark.buffer).mapError Error.wrongBuffer
    if mark.toStore != t.storage then throw .differentMark
    let sensitivity ← CheckedInput.require .unknownSensitivity mark.sensitive
    let pages ← t.pages
    return ⟨true,some sensitivity,pages⟩
  meaning e := SensitiveDataStorageInImproperlyLockedMemory e.model ()
  decideMeaning _ := inferInstance

end CWE.MemoryLock.C
