import Vulnology.CWE.RandomScheme
import Vulnology.CWE.CWE344InvariantEnvironmentValue

namespace CWE

/-- A completed encryption binds the actual key, method, input vector and
generating law to one invocation. Decryptions and rejected calls have no row. -/
structure EncryptionVectorUse (Call Key Method Vector Law : Type) where
  schemes : RandomScheme Call Law
  encrypts : Call → Key → Method → Vector → Law → Prop
  nonceMethod : Method → Prop

def EncryptionVectorUse.nonceAt (m : EncryptionVectorUse C K P V L) (c : C) (k : K) (v : V) : Prop :=
  ∃ p l, m.schemes.applied c l ∧ m.encrypts c k p v l ∧ m.nonceMethod p

def ReusingNonceKeyPair (m : EncryptionVectorUse C K P V L) (a b : C) : Prop :=
  a ≠ b ∧ ∃ k v, m.nonceAt a k v ∧ m.nonceAt b k v

/-- Applicable requirements and the quality of the actual generator have
separate owners. Uniqueness may be a bound on per-key collision probability
or a deterministic nonrepetition rule, as specified by the primitive. -/
structure IVRequirements (Key Method Law : Type) where
  usesIV : Method → Prop
  requiresUnique : Method → Prop
  requiresUnpredictable : Method → Prop
  sufficientlyUnique : Key → Method → Law → Prop
  sufficientlyUnpredictable : Key → Method → Law → Prop

def IVRequirements.shortfall (r : IVRequirements K P L) (k : K) (p : P) (l : L) : Prop :=
  (r.requiresUnique p ∧ ¬ r.sufficientlyUnique k p l) ∨
  (r.requiresUnpredictable p ∧ ¬ r.sufficientlyUnpredictable k p l)

def GenerationOfWeakInitializationVector (m : EncryptionVectorUse C K P V L)
    (r : IVRequirements K P L) (c : C) : Prop :=
  m.schemes.Failure c fun l => ∃ k p v, m.encrypts c k p v l ∧ r.usesIV p ∧ r.shortfall k p l

/-- Prediction quality is assessed for the applied law under the same key
and method, before plaintext selection. A call must use the generated IV. -/
def GenerationOfPredictableIVWithCBCMode (m : EncryptionVectorUse C K P V L)
    (cbc : P → Prop) (r : IVRequirements K P L) (c : C) : Prop :=
  m.schemes.Failure c fun law => ∃ key method iv,
    m.encrypts c key method iv law ∧ cbc method ∧ ¬ r.sufficientlyUnpredictable key method law

namespace EncryptionVectorUse

/-- Each selected environment is one of exactly these two calls with this key. -/
def pair (m : EncryptionVectorUse C K P V L) (a b : C) (k : K) : EnvironmentValueUse Bool V where
  selected := fun side => m.nonceAt (if side then b else a) k
  mayVary := fun _ _ => False
  shouldVary := fun x y => x ≠ y ∧ a ≠ b

theorem pair_invariant {m : EncryptionVectorUse C K P V L} {a b : C}
    (reuse : ReusingNonceKeyPair m a b)
    (determinate : ∀ c k x y, m.nonceAt c k x → m.nonceAt c k y → x = y) :
    ∃ k, UseOfInvariantValueInDynamicallyChangingContext (m.pair a b k) := by
  obtain ⟨different,k,v,left,right⟩ := reuse
  refine ⟨k,v,?_,false,true,by decide,left,right,Or.inr ⟨by decide,different⟩⟩
  intro side x h
  cases side
  · exact determinate a k x v h left
  · exact determinate b k x v h right

/-- The external owner supplies the complete environment and its independent
variation requirement. A pair selected after seeing the values cannot establish
the universal premise for another or wider domain. -/
theorem reuse_to_344 {m : EncryptionVectorUse C K P V L} {a b : C} (target : EnvironmentValueUse E V)
    (reuse : ReusingNonceKeyPair m a b)
    (left right : E) (distinct : left ≠ right) (varies : target.mayVary left right ∨ target.shouldVary left right)
    (single : ∀ c k x y, m.nonceAt c k x → m.nonceAt c k y → x = y)
    (covered : ∀ k v, m.nonceAt a k v → m.nonceAt b k v →
      target.selected left v ∧ target.selected right v ∧
      ∀ env x, target.selected env x → m.nonceAt a k x ∨ m.nonceAt b k x) :
    UseOfInvariantValueInDynamicallyChangingContext target := by
  obtain ⟨_,k,v,first,second⟩ := reuse
  obtain ⟨atLeft,atRight,whole⟩ := covered k v first second
  refine ⟨v,?_,left,right,distinct,atLeft,atRight,varies⟩
  intro env x used
  exact (whole env x used).elim (fun h => single a k x v h first) (fun h => single b k x v h second)

theorem weak_to_330 {m : EncryptionVectorUse C K P V L} {r : IVRequirements K P L} {c : C}
    {use : RandomUse C L} (weak : GenerationOfWeakInitializationVector m r c) (relies : use.relies c)
    (relevant : ∀ l, m.schemes.applied c l →
      (∃ k p v, m.encrypts c k p v l ∧ r.usesIV p ∧ r.shortfall k p l) →
      use.consumes c l ∧ ¬ use.adequate c l) : UseOfInsufficientlyRandomValues m.schemes c use :=
  RandomScheme.securityUse_of_failure weak relies relevant

theorem one_call (m : EncryptionVectorUse C K P V L) (c : C) : ¬ ReusingNonceKeyPair m c c :=
  fun reuse => reuse.1 rfl

theorem separated_keys (m : EncryptionVectorUse C K P V L) (a b : C)
    (separate : ∀ k x y, m.nonceAt a k x → ¬ m.nonceAt b k y) : ¬ ReusingNonceKeyPair m a b := by
  rintro ⟨_,k,v,left,right⟩
  exact separate k v v left right

end EncryptionVectorUse

namespace EncryptionIV

/-- The abstract stream permits checking a wider environment even when a
chosen pair reuses a value. This is a mathematical countermodel. -/
def samples (values : Nat → Nat) : EncryptionVectorUse Nat Unit Unit Nat Unit where
  schemes := ⟨fun _ _ => True⟩
  encrypts := fun c _ _ v _ => v = values c
  nonceMethod := fun _ => True

theorem reuse_and_varied_environment :
    ReusingNonceKeyPair (samples (fun c => c / 2)) 0 1 ∧
    ¬ UseOfInvariantValueInDynamicallyChangingContext
      (⟨fun c v => v = c / 2, fun _ _ => False, fun a b => a ≠ b⟩ : EnvironmentValueUse Nat Nat) := by
  constructor
  · exact ⟨by decide,(),0,⟨(),(),trivial,rfl,trivial⟩,⟨(),(),trivial,rfl,trivial⟩⟩
  · exact EnvironmentValueUse.different_values_exclude_invariance _ (a := 0) (b := 2) (x := 0) (y := 1)
      rfl rfl (by decide)

def uniqueOnly : IVRequirements Unit Unit Unit := ⟨fun _ => True,fun _ => True,fun _ => False,
  fun _ _ _ => False,fun _ _ _ => True⟩

theorem unique_shortfall_without_330 :
    GenerationOfWeakInitializationVector (samples (fun c => c / 2)) uniqueOnly 0 ∧
    ¬ UseOfInsufficientlyRandomValues (samples (fun c => c / 2)).schemes 0
      (⟨fun _ => False,fun _ _ => True,fun _ _ => False⟩ : RandomUse Nat Unit) := by
  exact ⟨⟨(),trivial,(),(),0,rfl,trivial,Or.inl ⟨trivial,id⟩⟩,
    fun ⟨_,_,relies,_,_⟩ => relies⟩

end EncryptionIV
end CWE
