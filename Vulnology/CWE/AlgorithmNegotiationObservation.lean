import Vulnology.Theories.Material
import Vulnology.Theories.SecurityComparison
import Vulnology.CWE.ProtectionMechanism
import Vulnology.CWE.AlgorithmNegotiation

namespace CWE.AlgorithmNegotiation

inductive Suite where | sha256 | sha512
  deriving DecidableEq, Lean.FromJson

def Suite.tagBytes : Suite → Nat
  | .sha256 => 32
  | .sha512 => 64

inductive Order where | tagBits | bothMeetFloor | separateFamilies
  deriving Lean.FromJson

def Order.atLeast : Order → Suite → Suite → Bool
  | .tagBits, a, b => decide (b.tagBytes ≤ a.tagBytes)
  | .bothMeetFloor, a, b => decide (32 ≤ b.tagBytes → 32 ≤ a.tagBytes)
  | .separateFamilies, a, b => a == b

structure Observation where
  protective : Bool
  offered : List Suite
  enabled : List Suite
  selected : Option Suite
  order : Order

def Observation.model (e : Observation) : Model Unit Bool Unit Suite where
  protection := fun _ _ => e.protective
  negotiated := fun _ p q _ a => p = false ∧ q = true ∧ e.selected = some a
  supports := fun _ peer _ a => a ∈ (if peer then e.enabled else e.offered)
  atLeast := fun _ _ a b => e.order.atLeast a b

def Observation.finding (e : Observation) : Prop :=
  ∃ a, SelectionOfLessSecureAlgorithmDuringNegotiation e.model () false true () a

theorem Observation.decision (e : Observation) : e.finding ↔
    e.protective ∧ ∃ a ∈ e.offered, e.selected = some a ∧ a ∈ e.enabled ∧
    ∃ b ∈ e.offered, b ∈ e.enabled ∧ e.order.atLeast b a = true ∧ e.order.atLeast a b = false := by
  constructor
  · rintro ⟨a,_,g,⟨_,_,sel⟩,⟨left,right⟩,b,⟨l,r⟩,ge,lt⟩
    exact ⟨g,a,left,sel,right,b,l,r,ge,Bool.eq_false_iff.mpr lt⟩
  · rintro ⟨g,a,left,sel,right,b,l,r,ge,lt⟩
    exact ⟨a,by decide,g,⟨rfl,rfl,sel⟩,⟨left,right⟩,b,⟨l,r⟩,ge,Bool.eq_false_iff.mp lt⟩

def Observation.test (e : Observation) : Bool :=
  e.protective && e.offered.any (fun a => decide (e.selected = some a) && e.enabled.contains a &&
    e.offered.any (fun b => e.enabled.contains b && e.order.atLeast b a && !e.order.atLeast a b))

theorem Observation.test_iff (e : Observation) : e.test = true ↔ e.finding := by
  rw [e.decision]
  simp [Observation.test, List.any_eq_true, List.contains_iff_mem, and_assoc]

instance (e : Observation) : Decidable e.finding := decidable_of_iff _ e.test_iff

def weaker : Observation := ⟨true,[.sha256,.sha512],[.sha256,.sha512],some .sha256,.tagBits⟩

theorem no_global_order :
    let e := { weaker with order := .separateFamilies }
    ¬ e.finding ∧ ¬ Greatest (e.model.common () false true ()) (e.model.atLeast () ()) .sha256 := by
  refine ⟨by decide,?_⟩
  intro h
  have member : Suite.sha512 ∈ [Suite.sha256,.sha512] := by simp
  have impossible := h .sha512 ⟨member,member⟩
  cases impossible

theorem alternate_protection : weaker.finding ∧
    ¬ ProtectionMechanismFailure (Protection.single (fun _ : Unit => True) (fun _ => True) (fun _ => True)) () () := by
  exact ⟨by decide, Protection.effective (c := ()) trivial trivial trivial⟩

end CWE.AlgorithmNegotiation
