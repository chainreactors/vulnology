import Vulnology.CWE.ObjectHash
import Vulnology.Mod.CallerSpecification
import Vulnology.CWE.ComparisonModel

namespace CWE.ObjectHash

variable {A H : Type} (equal : A → A → Bool) (code : A → H)

/-- One use of the object methods. The host supplies whether the pair of
hashes was actually produced and which authority requires the hash law. -/
def specification (observed : A × A → Prop) (required : A × A → CallerSpecification.Origin → Prop) :
    CallerSpecification.Model (A × A) Unit Unit (H × H) Unit where
  behavior _ := {
    inScope := fun _ => True
    specified := fun _ _ _ => True
    performs := fun pair _ _ output => observed pair ∧ output = (code pair.1, code pair.2)
    conforms := fun pair _ _ output => equal pair.1 pair.2 = true → output.1 = output.2 }
  required pair _ _ authority _ := required pair authority

theorem required_use_violates {equal : A → A → Bool} {code : A → H} {pair : A × A}
    {seen : A × A → Prop} {required : A × A → CallerSpecification.Origin → Prop} {authority}
    (wrong : InconsistentObjectHash equal code pair.1 pair.2)
    (actual : seen pair) (applies : required pair authority) :
    ImproperFollowingOfSpecificationByCaller (specification equal code seen required) pair :=
  ⟨authority, (), trivial, (), (), (code pair.1, code pair.2), ⟨trivial, applies⟩,
   ⟨actual, rfl⟩, fun conforms => wrong.2 (conforms wrong.1)⟩

/-- Interpret a performed hash comparison used to distinguish the two objects.
Unequal hash codes may rule a pair out only if the objects are unequal. -/
def comparison [DecidableEq H] (used : A × A → Bool) (relevant : A × A → Prop) :
    Comparison (A × A) A Bool where
  inScope _ := True
  reached p := used p = true
  left := Prod.fst
  right := Prod.snd
  result p := if used p then some (decide (code p.1 = code p.2)) else none
  securityRelevant := relevant
  correct _ a b result := equal a b = true → result = true

theorem relevant_comparison_violates [DecidableEq H] {equal : A → A → Bool} {code : A → H}
    {used : A × A → Bool} {relevant : A × A → Prop} {p : A × A}
    (wrong : InconsistentObjectHash equal code p.1 p.2) (actual : used p = true) (security : relevant p) :
    IncorrectComparison (comparison equal code used relevant) p := by
  refine ⟨security, false, ⟨trivial, actual, ?_⟩, fun correct => Bool.noConfusion (correct wrong.1)⟩
  simp [comparison, actual, wrong.2]

end CWE.ObjectHash
