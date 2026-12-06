import Vulnology.Core.Verify
import Vulnology.CWE.NullPointerCWE476
import Vulnology.CWE.CWE416UseAfterFree
import Vulnology.CWE.CWE415DoubleFree
import Vulnology.CWE.CWE772MissingResourceRelease

namespace Vulnology.Adapters.MemoryAndResource

open CWE Vulnology.Core

/-! ### CWE-476: NULL Pointer Dereference -/

structure NullDerefEvidence where
  inScope : Bool
  dereferences : Bool
  expectedValid : Bool
  isNull : Bool
  deriving DecidableEq, Repr

def NullDerefEvidence.toModel (e : NullDerefEvidence) : PointerDereference Unit Unit where
  inScope := fun _ => e.inScope = true
  dereferences := fun _ _ => e.dereferences = true
  expectedValid := fun _ _ => e.expectedValid = true
  isNull := fun _ => e.isNull = true

def checkNullDeref (e : NullDerefEvidence) : Bool :=
  e.inScope && e.dereferences && e.expectedValid && e.isNull

theorem checkNullDeref_sound (e : NullDerefEvidence) :
    checkNullDeref e = true ↔ NullPointerDereference e.toModel () := by
  cases e with
  | mk inScope deref exp isN =>
    cases inScope <;> cases deref <;> cases exp <;> cases isN <;>
      simp [checkNullDeref, NullPointerDereference, NullDerefEvidence.toModel]

instance : DecidableWeakness NullDerefEvidence (fun e => NullPointerDereference e.toModel ()) where
  check := checkNullDeref
  sound := checkNullDeref_sound

/-! ### CWE-416 (Use After Free) & CWE-415 (Double Free) over Explicit Event Traces -/

inductive MemEvent where
  | alloc
  | use
  | free
  deriving DecidableEq, Repr

structure MemTraceEvidence where
  inScope : Bool
  events : List MemEvent
  deriving DecidableEq, Repr

def MemTraceEvidence.toMem (e : MemTraceEvidence) : MemoryManagement Unit Nat Unit where
  release := {
    history := {
      before := fun i j => i < j
      irreflexive := Nat.lt_irrefl
      transitive := Nat.lt_trans
      inScope := fun _ _ => e.inScope = true
      acquired := fun _ i => e.events[i]? = some .alloc
      lifetimeEnded := fun _ i => e.events[i]? = some .free
      released := fun _ i => e.events[i]? = some .free
      expired := fun _ _ => False
      revoked := fun _ _ => False
      operates := fun _ i => e.events[i]? = some .use
    }
    releaseDue := fun _ _ => True
    correctRelease := fun _ i => e.events[i]? = some .free
  }
  allocates := fun _ i _ => e.events[i]? = some .alloc
  freeCall := fun _ i _ => e.events[i]? = some .free
  references := fun _ i _ => e.events[i]? = some .use
  availableForReuse := fun _ _ => False

/-- Structurally recursive search on `List MemEvent` (reduces by `rfl` in the kernel without `WellFounded.fix`). -/
private def findEventAfter (target : MemEvent) (minIdx : Nat) : Nat → List MemEvent → Option Nat
  | _, [] => none
  | idx, h :: t =>
    if minIdx ≤ idx && h == target then some idx
    else findEventAfter target minIdx (idx + 1) t

private theorem findEventAfter_spec (target : MemEvent) (minIdx cur idx : Nat) (xs : List MemEvent)
    (h : findEventAfter target minIdx cur xs = some idx) :
    minIdx ≤ idx ∧ cur ≤ idx ∧ xs[idx - cur]? = some target := by
  induction xs generalizing cur with
  | nil => cases h
  | cons hd tl ih =>
    unfold findEventAfter at h
    split at h
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
      have hIdx : cur = idx := Option.some.inj h
      subst hIdx
      exact ⟨hCond.1, Nat.le_refl _, by simp [hCond.2]⟩
    · rcases ih (cur + 1) h with ⟨hMin, hCur, hGet⟩
      have hPos : 0 < idx - cur := by omega
      have hSub : idx - (cur + 1) = (idx - cur) - 1 := by omega
      refine ⟨hMin, by omega, ?_⟩
      cases hDiff : idx - cur with
      | zero => omega
      | succ k =>
        rw [hDiff] at hSub
        simpa [hSub] using hGet

private def findEventFrom (xs : List MemEvent) (target : MemEvent) (start : Nat) : Option Nat :=
  findEventAfter target start 0 xs

private theorem findEventFrom_spec {xs : List MemEvent} {target : MemEvent} {start idx : Nat}
    (h : findEventFrom xs target start = some idx) :
    start ≤ idx ∧ xs[idx]? = some target := by
  have ⟨hMin, _, hGet⟩ := findEventAfter_spec target start 0 idx xs h
  simpa using And.intro hMin hGet

/-- Witness predicate for CWE-416: trace contains ordered `alloc < free < use`. -/
def checkUseAfterFree (e : MemTraceEvidence) : Bool :=
  if !e.inScope then false
  else match findEventFrom e.events .alloc 0 with
  | none => false
  | some a =>
    match findEventFrom e.events .free (a + 1) with
    | none => false
    | some f => (findEventFrom e.events .use (f + 1)).isSome

theorem checkUseAfterFree_sound (e : MemTraceEvidence)
    (h : checkUseAfterFree e = true) :
    ∃ m, UseAfterFree e.toMem () m := by
  unfold checkUseAfterFree at h
  cases hScope : e.inScope
  · rw [hScope] at h; cases h
  rw [hScope] at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hA : findEventFrom e.events .alloc 0 with
  | none => rw [hA] at h; cases h
  | some a =>
    rw [hA] at h
    dsimp only at h
    cases hF : findEventFrom e.events .free (a + 1) with
    | none => rw [hF] at h; cases h
    | some f =>
      rw [hF] at h
      dsimp only at h
      cases hU : findEventFrom e.events .use (f + 1) with
      | none => rw [hU] at h; cases h
      | some u =>
        have ⟨_, hAlloc⟩ := findEventFrom_spec hA
        have ⟨hAF, hFree⟩ := findEventFrom_spec hF
        have ⟨hFU, hUse⟩ := findEventFrom_spec hU
        exact ⟨u, hScope, a, f, (), (), hAlloc, hAF, hFree, hFU, hUse⟩

/-- Lift CWE-416 -> CWE-672 (Operation After Release). -/
theorem lift_416_to_672 {e : MemTraceEvidence} (h : ∃ m, UseAfterFree e.toMem () m) :
    ∃ m, OperationAfterRelease e.toMem.release.history () m := by
  rcases h with ⟨m, hm⟩
  exact ⟨m, useAfterFree_with_operation_binding_implies_operationAfterRelease hm (fun _ hr => hr)⟩

/-- Witness predicate for CWE-415: trace contains ordered `alloc < free1 < free2`. -/
def checkDoubleFree (e : MemTraceEvidence) : Bool :=
  if !e.inScope then false
  else match findEventFrom e.events .alloc 0 with
  | none => false
  | some a =>
    match findEventFrom e.events .free (a + 1) with
    | none => false
    | some f1 => (findEventFrom e.events .free (f1 + 1)).isSome

theorem checkDoubleFree_sound (e : MemTraceEvidence)
    (h : checkDoubleFree e = true) :
    ∃ m, DoubleFree e.toMem () m := by
  unfold checkDoubleFree at h
  cases hScope : e.inScope
  · rw [hScope] at h; cases h
  rw [hScope] at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hA : findEventFrom e.events .alloc 0 with
  | none => rw [hA] at h; cases h
  | some a =>
    rw [hA] at h
    dsimp only at h
    cases hF1 : findEventFrom e.events .free (a + 1) with
    | none => rw [hF1] at h; cases h
    | some f1 =>
      rw [hF1] at h
      dsimp only at h
      cases hF2 : findEventFrom e.events .free (f1 + 1) with
      | none => rw [hF2] at h; cases h
      | some f2 =>
        have ⟨_, hAlloc⟩ := findEventFrom_spec hA
        have ⟨hAF1, hFree1⟩ := findEventFrom_spec hF1
        have ⟨hF1F2, hFree2⟩ := findEventFrom_spec hF2
        exact ⟨f2, hScope, a, f1, (), (), hAlloc, hAF1, hFree1, hF1F2, hFree2⟩

/-! ### CWE-772 (Missing Resource Release) -> CWE-404 (Improper Resource Release) -/

inductive ResourceEvent where
  | acquire
  | endLifetime
  | release
  | corruptRelease
  deriving DecidableEq, Repr

structure ResourceTraceEvidence where
  inScope : Bool
  releaseDue : Bool
  events : List ResourceEvent
  deriving DecidableEq, Repr

def ResourceTraceEvidence.toRelease (e : ResourceTraceEvidence) : ResourceRelease Unit Nat where
  history := {
    before := fun i j => i < j
    irreflexive := Nat.lt_irrefl
    transitive := Nat.lt_trans
    inScope := fun _ _ => e.inScope = true
    acquired := fun _ i => e.events[i]? = some .acquire
    lifetimeEnded := fun _ i => e.events[i]? = some .endLifetime
    released := fun _ i => e.events[i]? = some .release ∨ e.events[i]? = some .corruptRelease
    expired := fun _ _ => False
    revoked := fun _ _ => False
    operates := fun _ _ => False
  }
  releaseDue := fun _ _ => e.releaseDue = true
  correctRelease := fun _ i => e.events[i]? = some .release

private theorem lt_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length := by
  by_cases hi : i < xs.length
  · exact hi
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h
    cases h

private theorem mem_iff_exists_getElem? {α : Type} {xs : List α} {x : α} :
    x ∈ xs ↔ ∃ i, i < xs.length ∧ xs[i]? = some x := by
  constructor
  · intro h
    rcases List.getElem_of_mem h with ⟨i, hi, rfl⟩
    exact ⟨i, hi, List.getElem?_eq_getElem hi⟩
  · rintro ⟨i, hi, hGet⟩
    rw [List.getElem?_eq_getElem hi] at hGet
    have := Option.some.inj hGet
    subst this
    exact List.getElem_mem hi

/-- CWE-404: Improper Resource Release at end of observed trace (`observed = events.length`). -/
def checkImproperRelease (e : ResourceTraceEvidence) : Bool :=
  e.inScope && e.releaseDue && !decide (ResourceEvent.release ∈ e.events)

theorem checkImproperRelease_sound (e : ResourceTraceEvidence) :
    checkImproperRelease e = true ↔ ImproperResourceRelease e.toRelease () e.events.length := by
  unfold checkImproperRelease ImproperResourceRelease ResourceTraceEvidence.toRelease
  dsimp only [ResourceHistory.AtOrBefore]
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    rcases h with ⟨⟨hScope, hDue⟩, hNoRel⟩
    refine ⟨hScope, hDue, ?_⟩
    rintro ⟨i, _, _, hCorr⟩
    exact hNoRel (mem_iff_exists_getElem?.mpr ⟨i, lt_of_getElem?_eq_some hCorr, hCorr⟩)
  · rintro ⟨hScope, hDue, hNo⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨⟨hScope, hDue⟩, fun hMem => ?_⟩
    rcases mem_iff_exists_getElem?.mp hMem with ⟨i, hi, hGet⟩
    exact hNo ⟨i, Or.inl hi, Or.inl hGet, hGet⟩

instance : DecidableWeakness ResourceTraceEvidence
    (fun e => ImproperResourceRelease e.toRelease () e.events.length) where
  check := checkImproperRelease
  sound := checkImproperRelease_sound

/-- CWE-772: Missing Release of Resource after Effective Lifetime. -/
def checkMissingRelease (e : ResourceTraceEvidence) : Bool :=
  e.inScope && e.releaseDue &&
    decide (ResourceEvent.acquire ∈ e.events) && decide (ResourceEvent.endLifetime ∈ e.events) &&
    !decide (ResourceEvent.release ∈ e.events) && !decide (ResourceEvent.corruptRelease ∈ e.events)

theorem checkMissingRelease_sound (e : ResourceTraceEvidence) :
    checkMissingRelease e = true ↔ MissingResourceRelease e.toRelease () e.events.length := by
  unfold checkMissingRelease MissingResourceRelease ResourceTraceEvidence.toRelease
  dsimp only [ResourceHistory.AtOrBefore]
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h
    rcases h with ⟨⟨⟨⟨⟨hScope, hDue⟩, hAcq⟩, hEnd⟩, hNoRel⟩, hNoCor⟩
    rcases mem_iff_exists_getElem?.mp hAcq with ⟨ia, hia, hGa⟩
    rcases mem_iff_exists_getElem?.mp hEnd with ⟨ie, hie, hGe⟩
    refine ⟨hScope, hDue, ⟨ia, Or.inl hia, hGa⟩, ⟨ie, hie, hGe⟩, ?_⟩
    rintro ⟨i, _, hRel | hCor⟩
    · exact hNoRel (mem_iff_exists_getElem?.mpr ⟨i, lt_of_getElem?_eq_some hRel, hRel⟩)
    · exact hNoCor (mem_iff_exists_getElem?.mpr ⟨i, lt_of_getElem?_eq_some hCor, hCor⟩)
  · rintro ⟨hScope, hDue, ⟨ia, _, hGa⟩, ⟨ie, _, hGe⟩, hNo⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨hScope, hDue⟩,
      mem_iff_exists_getElem?.mpr ⟨ia, lt_of_getElem?_eq_some hGa, hGa⟩⟩,
      mem_iff_exists_getElem?.mpr ⟨ie, lt_of_getElem?_eq_some hGe, hGe⟩⟩, ?_⟩, ?_⟩
    · intro hMem
      rcases mem_iff_exists_getElem?.mp hMem with ⟨i, hi, hG⟩
      exact hNo ⟨i, Or.inl hi, Or.inl hG⟩
    · intro hMem
      rcases mem_iff_exists_getElem?.mp hMem with ⟨i, hi, hG⟩
      exact hNo ⟨i, Or.inl hi, Or.inr hG⟩

instance : DecidableWeakness ResourceTraceEvidence
    (fun e => MissingResourceRelease e.toRelease () e.events.length) where
  check := checkMissingRelease
  sound := checkMissingRelease_sound

/-- Lift CWE-772 -> CWE-404 (unconditional). -/
theorem lift_772_to_404 {e : ResourceTraceEvidence}
    (h : MissingResourceRelease e.toRelease () e.events.length) :
    ImproperResourceRelease e.toRelease () e.events.length :=
  missingResourceRelease_implies_improperResourceRelease h

end Vulnology.Adapters.MemoryAndResource
