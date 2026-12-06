import Vulnology.CWE.DescriptorRuntime
import Vulnology.CWE.ResourceTrace

/-! Project a selected process-local descriptor from canonical dispatch frames.
Fork and exec receipts enumerate the actual child slots retained by the runtime.
A binding begins at the frame that created the slot, including an inherited one. -/
namespace CWE.DescriptorLifetimeSource

open DescriptorRuntime ResourceTrace

structure Key where
  owner : Nat
  descriptor : Nat
  deriving DecidableEq

private def Key.matches (k : Key) (owner fd : Nat) : Bool :=
  k.owner == owner && k.descriptor == fd

private def retained (machine : Machine) (frame : Frame) (k : Key) : Bool :=
  machine.exposures.any fun exposure =>
    exposure.invocation.command == frame.index &&
    k.matches exposure.slot.owner.reference exposure.slot.descriptor

private inductive Binding where
  | absent | live (start : Nat) | closed (start : Nat)

private def Binding.lifetime : Binding → Option Nat
  | .absent => none
  | .live start | .closed start => some start

inductive Error where
  | preparation (reason : Failure)
  | dispatch (site : Nat) (reason : Failure)
  | unreached (site : Nat) (stoppedAt : Option Nat) (reason : Option Failure)
  | neverBound (key : Key) (site : Nat) (reason : Option Failure)
  | inconsistentBinding (site : Nat)
  deriving DecidableEq

private def Binding.touch (b : Binding) (frame : Frame) (closing : Bool) :
    Except Error (Binding × Record) :=
  match b, frame.error with
  | .live id, none => if closing then .ok (.closed id, .closeHandle id true true)
                      else .ok (b, .useHandle id)
  | .closed id, some .unknownSlot =>
    .ok (b, if closing then .closeHandle id false false else .useHandle id)
  | .absent, some .unknownSlot => .ok (.absent, .observe)
  | _, _ => .error (.inconsistentBinding frame.index)

private def project (machine : Machine) (k : Key) (b : Binding) (frame : Frame) :
    Except Error (Binding × Record) := do
  match frame.error, frame.input with
  | none, _ => pure ()
  | some .unknownSlot, .close .. | some .unknownSlot, .read .. |
      some .unknownSlot, .write .. | some .unknownSlot, .setFlags .. => pure ()
  | some reason, _ => throw (.dispatch frame.index reason)
  let kept := (b, Record.observe)
  match frame.input with
  | .open owner _ fd .. =>
    if !k.matches owner fd then return kept
    return (.live frame.index, .openHandle frame.index)
  | .forkChild _ child =>
    if k.owner == child && retained machine frame k then
      return (.live frame.index, .openHandle frame.index)
    return kept
  | .execChild child =>
    if let .live id := b then
      if k.owner == child && !retained machine frame k then
        return (.closed id, .closeHandle id true true)
    return kept
  | .close owner fd => if k.matches owner fd then b.touch frame true else pure kept
  | .read owner fd | .write owner fd _ | .setFlags owner fd _ =>
    if k.matches owner fd then b.touch frame false else pure kept
  | .unsupported feature => throw (.dispatch frame.index (.unsupportedInput feature))

structure Observation where
  records : List Record
  moment : Fin records.length
  descriptor : Nat

def inspectEvaluation (actual : Evaluation) (k : Key) (site : Nat) : Except Error Observation := do
  let machine ← actual.state.mapError Error.preparation
  let frame ← CheckedInput.require (.unreached site machine.failureAt machine.failure) machine.frames[site]?
  let mut binding := Binding.absent
  let mut reversed := []
  for event in machine.frames.take (site + 1) do
    let (next, record) ← project machine k binding event
    binding := next
    reversed := record :: reversed
  let id ← CheckedInput.require (.neverBound k site frame.error) binding.lifetime
  let records := reversed.reverse
  if h : site < records.length then return ⟨records, ⟨site, h⟩, id⟩
  throw (.inconsistentBinding site)

abbrev inspect (run : ActualRun) := inspectEvaluation run.result.1

end CWE.DescriptorLifetimeSource
