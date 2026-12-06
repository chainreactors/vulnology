namespace ClaimObservation

/-- A documented assertion names an aspect of a specific portion. `site`
identifies its independently supplied evidence, such as a document or comment. -/
structure Claim (Portion Aspect Value Site : Type) where
  portion : Portion
  aspect : Aspect
  value : Value
  site : Site

structure Behavior (Portion Aspect Value : Type) where
  portion : Portion
  observe : Aspect → Option Value

/-- An unobserved aspect provides no basis to refute or confirm a claim. -/
inductive Comparison where
  | supported | contradicted | unknown
  deriving DecidableEq

def Claim.compare {Portion Aspect Value Site : Type} [DecidableEq Portion] [DecidableEq Value]
    (claim : Claim Portion Aspect Value Site) (behavior : Behavior Portion Aspect Value) : Comparison :=
  if claim.portion != behavior.portion then .unknown
  else match behavior.observe claim.aspect with
    | none => .unknown
    | some actual => if claim.value = actual then .supported else .contradicted

theorem Claim.contradicted_iff {Portion Aspect Value Site : Type}
    [DecidableEq Portion] [DecidableEq Value]
    (claim : Claim Portion Aspect Value Site) (behavior : Behavior Portion Aspect Value) :
    claim.compare behavior = .contradicted ↔
      claim.portion = behavior.portion ∧
        ∃ actual, behavior.observe claim.aspect = some actual ∧ claim.value ≠ actual := by
  by_cases same : claim.portion = behavior.portion
  · cases observed : behavior.observe claim.aspect with
    | none => simp [Claim.compare, same, observed]
    | some actual =>
      by_cases equal : claim.value = actual <;> simp [Claim.compare, same, observed, equal]
  · simp [Claim.compare, same]

def Contradicted {Portion Aspect Value Site : Type} [DecidableEq Portion] [DecidableEq Value]
    (claims : List (Claim Portion Aspect Value Site)) (behavior : Behavior Portion Aspect Value) : Prop :=
  ∃ claim ∈ claims, claim.compare behavior = .contradicted

instance {Portion Aspect Value Site : Type} [DecidableEq Portion] [DecidableEq Value]
    (claims : List (Claim Portion Aspect Value Site)) (behavior : Behavior Portion Aspect Value) :
    Decidable (Contradicted claims behavior) := by
  unfold Contradicted
  infer_instance

end ClaimObservation
