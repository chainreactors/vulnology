import Vulnology.Theories.Material
import Vulnology.CWE.ComponentTrust

namespace CWE.ComponentTrust

inductive Aspect where | security | reliability | updateability | maintainability
  deriving DecidableEq, Lean.FromJson

structure Rating where
  aspect : Aspect
  adequate : Bool
  deriving Lean.FromJson

structure Review where
  required : List Aspect
  ratings : List Rating
  deriving Lean.FromJson

def Review.status (r : Review) (a : Aspect) : Option Bool :=
  (r.ratings.find? (fun row => row.aspect == a)).map (·.adequate)

/-- The two components are the application and its executed dependency. The
host approves this boundary and the applicable assurance expectations. -/
def Review.model (r : Review) (sufficient : Aspect → Prop) : ComponentTrust Bool Aspect where
  part _ := True
  uses c := c = true
  expects _ a := a ∈ r.required
  sufficient _ := sufficient

def Review.agrees (r : Review) (sufficient : Aspect → Prop) :=
  ∀ a b, r.status a = some b → (sufficient a ↔ b = true)

def Review.meaning (r : Review) := ∀ sufficient, r.agrees sufficient →
  RelianceOnInsufficientlyTrustworthyComponent (r.model sufficient) true

def Review.test (r : Review) := r.required.any (fun a => r.status a == some false)

theorem Review.correct (r : Review) : r.test = true ↔ r.meaning := by
  simp only [test, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨a, required, failed⟩ sufficient agrees
    exact ⟨⟨trivial, rfl, false, trivial, by decide⟩, a, required, fun h => Bool.noConfusion ((agrees a false failed).mp h)⟩
  · intro all
    let possible (a : Aspect) := r.status a ≠ some false
    have compatible : r.agrees possible := by
      intro a b h
      cases b <;> simp [possible, h]
    obtain ⟨_, a, required, inadequate⟩ := all possible compatible
    exact ⟨a, required, Classical.not_not.mp inadequate⟩

inductive Error where | duplicateAspect | missingRating (aspect : Aspect)
  deriving DecidableEq

def Review.check (r : Review) : Except Error Review :=
  if !r.required.Nodup || !(r.ratings.map (·.aspect)).Nodup then .error .duplicateAspect
  else if r.test then .ok r
  else match r.required.find? (fun a => (r.status a).isNone) with
    | some a => .error (.missingRating a)
    | none => .ok r

theorem Review.all_sufficient (r : Review) (known : ∀ a ∈ r.required, r.status a = some true)
    (sufficient : Aspect → Prop) (agrees : r.agrees sufficient) :
    ¬ RelianceOnInsufficientlyTrustworthyComponent (r.model sufficient) true :=
  sufficient_for_expectations_excludes_1357 fun a required => (agrees a true (known a required)).mpr rfl

/-- A checked negative result excludes the weakness under every completion of
the supplied ratings, including completions of irrelevant dimensions. -/
theorem Review.checked_negative {r : Review} (checked : r.check = .ok r) (negative : r.test = false)
    (sufficient : Aspect → Prop) (agrees : r.agrees sufficient) :
    ¬ RelianceOnInsufficientlyTrustworthyComponent (r.model sufficient) true := by
  apply r.all_sufficient _ sufficient agrees
  intro a member
  have noFailure := List.any_eq_false.mp negative a member
  have known : (r.required.find? (fun x => (r.status x).isNone)) = none := by
    cases h : r.required.find? (fun x => (r.status x).isNone) with
    | none => rfl
    | some x =>
      unfold Review.check at checked
      split at checked <;> simp [negative, h] at checked
  have present := List.find?_eq_none.mp known a member
  cases h : r.status a with
  | none => simp [h] at present
  | some b => cases b <;> simp_all

end CWE.ComponentTrust
