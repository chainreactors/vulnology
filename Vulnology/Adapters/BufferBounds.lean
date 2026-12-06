import Vulnology.Core.Verify
import Vulnology.CWE.BufferAccessRules

namespace Vulnology.Adapters.BufferBounds

open CWE Vulnology.Core

inductive BufferOp where
  | read | write
  deriving DecidableEq, Repr

/-- Typed evidence for an observed buffer memory access. -/
structure BufferEvidence where
  inScope : Bool
  extent : Nat
  offset : Int
  op : BufferOp
  deriving DecidableEq, Repr

def BufferEvidence.toAccess (e : BufferEvidence) : BufferAccess Unit Unit where
  inScope := fun _ => e.inScope = true
  extent := fun _ => e.extent
  reads := fun _ _ off => e.op = .read ∧ off = e.offset
  writes := fun _ _ off => e.op = .write ∧ off = e.offset

private def outOfBounds (extent : Nat) (offset : Int) : Bool :=
  decide (offset < 0 ∨ (extent : Int) ≤ offset)

private theorem outOfBounds_iff (extent : Nat) (offset : Int) :
    outOfBounds extent offset = true ↔ ¬ BufferPositionValid extent offset := by
  rw [outOfBounds, decide_eq_true_iff, bufferPosition_invalid_iff]

/-- CWE-125: Out-of-bounds Read. -/
def checkOOBRead (e : BufferEvidence) : Bool :=
  e.inScope && (e.op == .read) && outOfBounds e.extent e.offset

theorem checkOOBRead_sound (e : BufferEvidence) :
    checkOOBRead e = true ↔ OutOfBoundsRead e.toAccess () := by
  cases e with
  | mk inScope extent offset op =>
    cases inScope <;> cases op <;>
      simp [checkOOBRead, OutOfBoundsRead, BufferEvidence.toAccess, outOfBounds_iff]

instance : DecidableWeakness BufferEvidence (fun e => OutOfBoundsRead e.toAccess ()) where
  check := checkOOBRead
  sound := checkOOBRead_sound

/-- CWE-787: Out-of-bounds Write. -/
def checkOOBWrite (e : BufferEvidence) : Bool :=
  e.inScope && (e.op == .write) && outOfBounds e.extent e.offset

theorem checkOOBWrite_sound (e : BufferEvidence) :
    checkOOBWrite e = true ↔ OutOfBoundsWrite e.toAccess () := by
  cases e with
  | mk inScope extent offset op =>
    cases inScope <;> cases op <;>
      simp [checkOOBWrite, OutOfBoundsWrite, BufferEvidence.toAccess, outOfBounds_iff]

instance : DecidableWeakness BufferEvidence (fun e => OutOfBoundsWrite e.toAccess ()) where
  check := checkOOBWrite
  sound := checkOOBWrite_sound

/-- CWE-119: Improper Restriction of Operations within the Bounds of a Memory Buffer. -/
def checkImproperBufferBounds (e : BufferEvidence) : Bool :=
  e.inScope && outOfBounds e.extent e.offset

theorem checkImproperBufferBounds_sound (e : BufferEvidence) :
    checkImproperBufferBounds e = true ↔ ImproperBufferBounds e.toAccess () := by
  rw [improperBufferBounds_iff_read_or_write, ← checkOOBRead_sound, ← checkOOBWrite_sound]
  cases e with
  | mk inScope extent offset op =>
    cases inScope <;> cases op <;> simp [checkImproperBufferBounds, checkOOBRead, checkOOBWrite]

instance : DecidableWeakness BufferEvidence (fun e => ImproperBufferBounds e.toAccess ()) where
  check := checkImproperBufferBounds
  sound := checkImproperBufferBounds_sound

theorem lift_125_to_119 {e : BufferEvidence} (h : OutOfBoundsRead e.toAccess ()) :
    ImproperBufferBounds e.toAccess () :=
  outOfBoundsRead_implies_improperBufferBounds h

theorem lift_787_to_119 {e : BufferEvidence} (h : OutOfBoundsWrite e.toAccess ()) :
    ImproperBufferBounds e.toAccess () :=
  outOfBoundsWrite_implies_improperBufferBounds h

end Vulnology.Adapters.BufferBounds
