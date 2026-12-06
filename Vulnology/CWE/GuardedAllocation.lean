import Vulnology.Theories.Material
import Vulnology.CWE.BufferAccessRules
import Vulnology.Mod.BufferAllocation

namespace CWE.GuardedAllocation

inductive Storage where | stack | heap
  deriving DecidableEq, Lean.FromJson

/-- All inputs of the checked x86-64 C function, plus one activation and its
allocation outcome. Reusing an address in a later activation creates another object. -/
structure Request where
  activation : Nat
  rows : UInt32
  index : UInt32
  value : UInt8
  allocated : Bool
  deriving DecidableEq

structure Object where
  owner : Request
  storage : Storage
  deriving DecidableEq

structure Formula where
  stride : Nat
  extra : Nat
  deriving DecidableEq, Lean.FromJson

def Formula.size (f : Formula) (q : Request) := q.rows.toNat * f.stride + f.extra

structure Program where
  stackExtent : Nat
  stackLimit : Nat
  rowLimit : Nat
  size : Formula
  stackBound : stackLimit ≤ stackExtent
  fits : rowLimit * size.stride + size.extra ≤ 4294967295

def word : IntegerRange := ⟨0,4294967295,by decide⟩

def Program.evaluated (p : Program) (q : Request) := word.wrap (p.size.size q : Int)

def Program.reached (p : Program) (q : Request) := q.rows.toNat ≤ p.rowLimit

def Program.live (p : Program) (q : Request) := p.reached q ∧ q.allocated = true

def Program.extent (p : Program) (b : Object) : Nat :=
  match b.storage with | .stack => p.stackExtent | .heap => (p.evaluated b.owner).toNat

def Program.store (p : Program) (q : Request) (b : Object) (i : Int) : Prop :=
  b.owner = q ∧ i = (q.index.toNat : Int) ∧ match b.storage with
    | .stack => q.index.toNat < p.stackLimit
    | .heap => p.live q ∧ q.index.toNat < (p.evaluated q).toNat

def Program.buffers (p : Program) : AllocatedBuffers Request Object Nat Nat :=
  ⟨⟨fun _ => True, p.extent, fun _ _ _ => False, p.store⟩,
   fun b frame => b.storage = .stack ∧ frame = b.owner.activation,
   fun b lifetime => b.storage = .heap ∧ p.live b.owner ∧ lifetime = b.owner.activation⟩

abbrev Program.stackCriterion (p : Program) (q : Request) :=
  q.index.toNat < p.stackLimit ∧ p.stackExtent ≤ q.index.toNat

abbrev Program.heapCriterion (p : Program) (q : Request) :=
  p.live q ∧ q.index.toNat < (p.evaluated q).toNat ∧ (p.evaluated q).toNat ≤ q.index.toNat

theorem Program.stack_iff (p : Program) (q : Request) : StackBufferOverflow p.buffers q ↔ p.stackCriterion q := by
  constructor
  · rintro ⟨_,⟨owner,storage⟩,_,i,⟨rfl,_⟩,⟨rfl,rfl,guard⟩,beyond⟩
    exact ⟨guard,Int.ofNat_le.mp beyond⟩
  · rintro ⟨guard,beyond⟩
    exact ⟨trivial,⟨q,.stack⟩,q.activation,q.index.toNat,⟨rfl,rfl⟩,⟨rfl,rfl,guard⟩,Int.ofNat_le.mpr beyond⟩

theorem Program.heap_iff (p : Program) (q : Request) : HeapBufferOverflow p.buffers q ↔ p.heapCriterion q := by
  constructor
  · rintro ⟨_,⟨owner,storage⟩,_,i,⟨rfl,_,_⟩,⟨rfl,rfl,live,guard⟩,beyond⟩
    exact ⟨live,guard,Int.ofNat_le.mp beyond⟩
  · rintro ⟨live,guard,beyond⟩
    exact ⟨trivial,⟨q,.heap⟩,q.activation,q.index.toNat,⟨rfl,live,rfl⟩,⟨rfl,rfl,live,guard⟩,Int.ofNat_le.mpr beyond⟩

theorem Program.exact_on_path (p : Program) {q : Request} (onPath : p.reached q) :
    p.evaluated q = (p.size.size q : Int) := by
  apply word.wrap_eq_self
  have lim := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right p.size.stride onPath) p.size.extra) p.fits
  exact ⟨Int.ofNat_zero_le _, Int.ofNat_le.mpr lim⟩

/-- A bounded calculation after the row check; zero produced events on the
early-return path. A failed allocation still consumes its argument at the call. -/
def Program.integer (p : Program) : IntegerCalculation Request where
  calculation := ⟨p.reached, fun q result => p.reached q ∧ result = some (p.evaluated q),
    fun q result => result = some (p.size.size q : Int),
    fun q result use => p.reached q ∧ result = some (p.evaluated q) ∧ use = .resourceManagement⟩
  representation _ := word
  exact q := p.size.size q
  producedRepresentable := by
    intro q v produced
    exact Option.some.inj produced.2 ▸ word.wrap_in_range (p.size.size q)

def Program.chain (p : Program) (required : Formula) : OverflowAllocation Request Object where
  integer := p.integer
  access := p.buffers.access
  target q := ⟨q,.heap⟩
  needed := required.size
  extentFromResult _ amount := amount.toNat
  allocates q amount n := p.live q ∧ amount = p.evaluated q ∧ n = amount.toNat
  allocationFollowsResult _ _ _ actual := actual.2.2
  allocationConsumes := by
    rintro q amount n ⟨live,rfl,_⟩
    exact ⟨live.1,rfl,rfl⟩

/-- Normal form of the chain for this selected allocation and its own store. -/
abbrev Program.chainCriterion (p : Program) (required : Formula) (q : Request) :=
  p.live q ∧ required.size q ≤ p.size.size q ∧ 4294967295 < p.size.size q ∧
    p.evaluated q ≠ (p.size.size q : Int) ∧ (p.evaluated q).toNat < required.size q ∧
    q.index.toNat < (p.evaluated q).toNat ∧ (p.evaluated q).toNat ≤ q.index.toNat ∧
    q.index.toNat < required.size q

theorem Program.chain_iff (p : Program) (required : Formula) (q : Request) :
    IntegerOverflowToBufferOverflow (p.chain required) q ↔ p.chainCriterion required q := by
  constructor
  · rintro ⟨_,_,corrected,overflow,amount,n,i,⟨_,generated⟩,wrong,⟨live,rfl,rfl⟩,_,short,⟨_,rfl,_,guard⟩,outside,within⟩
    exact ⟨live,corrected,Int.ofNat_lt.mp overflow,fun equal => wrong (congrArg some equal),short,guard,
      Int.ofNat_le.mp outside,Int.ofNat_lt.mp within⟩
  · rintro ⟨live,corrected,overflow,wrong,short,guard,outside,within⟩
    exact ⟨live.1,trivial,corrected,Int.ofNat_lt.mpr overflow,p.evaluated q,(p.evaluated q).toNat,q.index.toNat,
      ⟨live.1,rfl⟩,fun exactValue => wrong (Option.some.inj exactValue),⟨live,rfl,rfl⟩,rfl,short,
      ⟨rfl,rfl,live,guard⟩,Int.ofNat_le.mpr outside,Int.ofNat_lt.mpr within⟩

theorem Program.stack_safe (p : Program) (q : Request) : ¬ StackBufferOverflow p.buffers q := by
  rw [p.stack_iff]
  exact fun ⟨inside,beyond⟩ => Nat.not_lt.mpr (Nat.le_trans p.stackBound beyond) inside

theorem Program.heap_safe (p : Program) (q : Request) : ¬ HeapBufferOverflow p.buffers q := by
  rw [p.heap_iff]
  exact fun ⟨_,inside,beyond⟩ => Nat.not_lt.mpr beyond inside

theorem Program.chain_safe (p : Program) (required : Formula) (q : Request) :
    ¬ IntegerOverflowToBufferOverflow (p.chain required) q := by
  rw [p.chain_iff]
  exact fun ⟨live,_,_,wrong,_⟩ => wrong (p.exact_on_path live.1)

theorem Program.other_lifetime (p : Program) {a b : Request} {site i} (different : a.activation ≠ b.activation) :
    ¬ p.buffers.access.writes a ⟨b,site⟩ i :=
  fun h => different (congrArg Request.activation h.1.symm)

end CWE.GuardedAllocation
