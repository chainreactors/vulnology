import Vulnology.Theories.Material

namespace CWE

inductive HashProperty where | preimage | secondPreimage | collision
  deriving DecidableEq, Lean.FromJson

namespace HashProperty

/-- The challenger supplies a digest for preimage resistance, a fixed message
for second-preimage resistance, and no target for collision resistance. -/
def Given (I D : Type) : HashProperty → Type
  | .preimage => D | .secondPreimage => I | .collision => Unit

def Answer (I : Type) : HashProperty → Type
  | .preimage | .secondPreimage => I | .collision => I × I

def success {I D : Type} (digest : I → D) : (p : HashProperty) → Given I D p → Answer I p → Prop
  | .preimage, target, x => digest x = target
  | .secondPreimage, original, x => x ≠ original ∧ digest x = digest original
  | .collision, (), (x,y) => x ≠ y ∧ digest x = digest y

theorem success_conditions (digest : I → D) (target : D) (original x y : I) :
    (success digest .preimage target x ↔ digest x = target) ∧
    (success digest .secondPreimage original x ↔ x ≠ original ∧ digest x = digest original) ∧
    (success digest .collision () (x,y) ↔ x ≠ y ∧ digest x = digest y) := ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem same_input_excluded (digest : I → D) (x : I) :
    ¬ success digest .secondPreimage x x ∧ ¬ success digest .collision () (x,x) := by simp [success]

end HashProperty

/-- A use includes the deployment, input distribution, available information and
security expectation. Both the success threshold and the resource allowance
belong to that same use. One favorable pair of inputs does not establish either. -/
structure HashSecurity (Use Scheme Resources : Type) where
  used : Use → Scheme → Prop
  expected : Use → HashProperty → Prop
  withinBudget : Use → Resources → Prop
  reachesChance : Use → Scheme → HashProperty → Resources → Prop

namespace HashSecurity

def Attainable (m : HashSecurity U S R) (u : U) (s : S) (p : HashProperty) : Prop :=
  ∃ r, m.withinBudget u r ∧ m.reachesChance u s p r

/-- Interpret the abstract assessment using one fixed-width, deterministic
digest on arbitrary messages. The independent chance assessment measures the
success event for this property under the specified deployment and resources. -/
def ofDigest {U S R : Type} (bits : S → Nat) (hash : (s : S) → List UInt8 → BitVec (bits s))
    (used : U → S → Prop) (expected : U → HashProperty → Prop) (budget : U → R → Prop)
    (chance : U → (s : S) → (p : HashProperty) → R →
      (p.Given (List UInt8) (BitVec (bits s)) → p.Answer (List UInt8) → Prop) → Prop) : HashSecurity U S R :=
  ⟨used, expected, budget, fun u s p r => chance u s p r (p.success (hash s))⟩

end HashSecurity

def UseOfWeakHash (m : HashSecurity U S R) (u : U) (s : S) : Prop :=
  m.used u s ∧ ∃ p, m.expected u p ∧ m.Attainable u s p

namespace HashSecurity

theorem outside_budget {m : HashSecurity U S R} {u s}
    (outside : ∀ p, m.expected u p → ∀ r, m.reachesChance u s p r → ¬ m.withinBudget u r) :
    ¬ UseOfWeakHash m u s := by
  rintro ⟨_,p,needed,r,allowed,achieves⟩
  exact outside p needed r achieves allowed

theorem no_expectations {m : HashSecurity U S R} {u s} (ordinary : ∀ p, ¬ m.expected u p) :
    ¬ UseOfWeakHash m u s := fun ⟨_,p,needed,_⟩ => ordinary p needed

theorem unselected {m : HashSecurity U S R} {u s} (unused : ¬ m.used u s) :
    ¬ UseOfWeakHash m u s := fun h => unused h.1

/-- The same selected algorithm and target chance can receive different
judgments solely because deployments allow different resources. -/
theorem same_scheme_different_budget :
    ∃ m : HashSecurity Bool Unit Nat, UseOfWeakHash m true () ∧ ¬ UseOfWeakHash m false () := by
  let m : HashSecurity Bool Unit Nat := ⟨fun _ _ => True, fun _ p => p = .collision,
    fun larger r => r ≤ if larger then 25 else 8, fun _ _ p r => p = .collision ∧ 20 ≤ r⟩
  refine ⟨m, ⟨trivial,.collision,rfl,20,by decide,rfl,Nat.le_refl _⟩, ?_⟩
  rintro ⟨_,_,_,r,allowed,_,needed⟩
  exact (by decide : ¬ 20 ≤ 8) (Nat.le_trans needed allowed)

end HashSecurity
end CWE
