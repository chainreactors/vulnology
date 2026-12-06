import Vulnology.Theories.Material
import Vulnology.CWE.EncryptionIv

namespace CWE.EncryptionIV

inductive Method where | gcm | cbc deriving DecidableEq, Lean.FromJson
inductive Generator where | counter | systemRandom deriving DecidableEq, Lean.FromJson

/-- One successfully constructed stream with an exclusive key. Its mutex orders
attempts. Exhaustion stays terminal. In CBC, a failed draw has no encryption. -/
inductive Stream where
  | counter (limit : Nat) (fits : limit ≤ 256)
  | random (adequatelyUnpredictable : Bool)

abbrev Draws := Nat → Option (Fin (2^128))
def Stream.method : Stream → Method | .counter .. => .gcm | .random _ => .cbc
def Stream.generator : Stream → Generator | .counter .. => .counter | .random _ => .systemRandom

def next (limit cursor : Nat) : Nat × Option Nat :=
  if cursor < limit then (cursor + 1, some (cursor % 256)) else (cursor,none)
def cursor (limit : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (next limit (cursor limit n)).1

theorem cursor_eq (limit n : Nat) : cursor limit n = min n limit := by
  induction n with
  | zero => simp [cursor]
  | succ n ih =>
    simp only [cursor,ih,next]
    split <;> simp_all <;> omega

theorem emission (limit : Nat) (fits : limit ≤ 256) (n : Nat) :
    (next limit (cursor limit n)).2 = if n < limit then some n else none := by
  rw [cursor_eq]
  by_cases h : n < limit
  · simp [next,Nat.min_eq_left (Nat.le_of_lt h),h,Nat.mod_eq_of_lt (by omega : n < 256)]
  · simp [next,Nat.min_eq_right (by omega : limit ≤ n),h]

def Stream.vector (s : Stream) (draws : Draws) (c : Nat) : Option Nat :=
  match s with
  | .counter limit _ => (next limit (cursor limit c)).2
  | .random _ => (draws c).map Fin.val

def Stream.model (s : Stream) (draws : Draws) : EncryptionVectorUse Nat Unit Method Nat Generator where
  schemes := ⟨fun c l => (s.vector draws c).isSome = true ∧ l = s.generator⟩
  encrypts := fun c _ p v l => p = s.method ∧ l = s.generator ∧ s.vector draws c = some v
  nonceMethod := fun p => p = .gcm

/-- GCM deterministic IVs satisfy uniqueness across the whole per-key stream.
The CBC requirement refers to a separate assessment of the same random generator. -/
def Stream.requirements (s : Stream) (draws : Draws) : IVRequirements Unit Method Generator where
  usesIV := fun _ => True
  requiresUnique := fun p => p = .gcm
  requiresUnpredictable := fun p => p = .cbc
  sufficientlyUnique := fun _ _ _ => ∀ a b v, s.vector draws a = some v → s.vector draws b = some v → a = b
  sufficientlyUnpredictable := fun _ _ l =>
    match s with | .random adequate => l = .systemRandom ∧ adequate = true | .counter .. => False

theorem counter_injective (n : Nat) (bound : n ≤ 256) (d : Draws) :
    ∀ a b v, (Stream.counter n bound).vector d a = some v → (Stream.counter n bound).vector d b = some v → a = b := by
  intro a b v ha hb
  simp only [Stream.vector,emission n bound] at ha hb
  split at ha <;> split at hb <;> simp_all

theorem counter_no_reuse (n : Nat) (bound : n ≤ 256) (d : Draws) (a b : Nat) :
    ¬ ReusingNonceKeyPair ((Stream.counter n bound).model d) a b := by
  rintro ⟨different,_,v,⟨_,_,_,⟨_,_,ha⟩,_⟩,⟨_,_,_,⟨_,_,hb⟩,_⟩⟩
  exact different (counter_injective n bound d a b v ha hb)

theorem counter_no_weak_iv (n : Nat) (bound : n ≤ 256) (d : Draws) (c : Nat) :
    ¬ GenerationOfWeakInitializationVector ((Stream.counter n bound).model d) ((Stream.counter n bound).requirements d) c := by
  rintro ⟨_,_,_,_,_,⟨rfl,rfl,_⟩,_,bad⟩
  rcases bad with ⟨_,bad⟩ | ⟨bad,_⟩
  · exact bad (counter_injective n bound d)
  · cases bad

theorem random_weak_iff (enough : Bool) (d : Draws) (c : Nat) :
    GenerationOfWeakInitializationVector ((Stream.random enough).model d) ((Stream.random enough).requirements d) c ↔
    (d c).isSome = true ∧ enough = false := by
  cases h : d c with
  | none => simp [GenerationOfWeakInitializationVector, RandomScheme.Failure,Stream.model,Stream.vector,h]
  | some v =>
    cases enough <;> simp [GenerationOfWeakInitializationVector, RandomScheme.Failure, Stream.model,Stream.vector,
      Stream.generator,Stream.method,Stream.requirements,IVRequirements.shortfall,h]

end CWE.EncryptionIV
