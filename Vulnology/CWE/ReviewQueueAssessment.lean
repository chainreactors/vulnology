import Vulnology.Theories.Material
import Vulnology.CWE.ReviewQueueTrace
import Vulnology.Theories.CheckedAssessment

namespace CWE.ReviewQueue

open FiniteRandomness

structure EntropyMinimum where
  metric : Metric
  bits : Nat
  deriving Lean.FromJson

inductive Quality where
  | entropy (rule : EntropyMinimum)
  | capacity (minimum : Nat)
  deriving Lean.FromJson

def Quality.supported : Quality → Bool
  | .entropy rule => rule.bits ≤ 32
  | .capacity _ => true

def Quality.shortfall : Quality → Law Nat → Bool
  | .entropy rule, law => decide ((law.concentration rule.metric).belowBits rule.bits)
  | .capacity minimum, law => decide (law.space.values.length < minimum)

structure SecurityRequirement where
  relies : Bool
  quality : Quality
  deriving Lean.FromJson

inductive Facet where | security | entropy | capacity

abbrev Facet.Rule : Facet → Type
  | .security => SecurityRequirement
  | .entropy => EntropyMinimum
  | .capacity => Nat

def Facet.quality : (f : Facet) → f.Rule → Quality
  | .security, r => r.quality
  | .entropy, r => .entropy r
  | .capacity, n => .capacity n

structure Evidence (f : Facet) extends Observation where
  rule : f.Rule

def Evidence.securityUse (e : Evidence .security) : RandomUse Unit (Law Nat) :=
  ⟨fun _ => e.rule.relies = true, fun _ law => e.queued = true ∧ law = e.law,
   fun _ law => e.rule.quality.shortfall law = false⟩

def Facet.meaning : (f : Facet) → Evidence f → Prop
  | .security, e => UseOfInsufficientlyRandomValues (.observed e.law) () e.securityUse
  | .entropy, e => InsufficientEntropy (.observed e.law) () (entropyRule e.rule.metric e.rule.bits)
  | .capacity, e => SmallSpaceOfRandomValues (.observed e.law) () (spaceRule e.rule)

def violated (f : Facet) (e : Evidence f) : Bool :=
  let short := (f.quality e.rule).shortfall e.law
  match f, e with
  | .security, security => security.rule.relies && security.queued && short
  | _, _ => short

theorem correct (f : Facet) (e : Evidence f) : violated f e = true ↔ f.meaning e := by
  cases f with
  | security =>
    simp [Facet.meaning, UseOfInsufficientlyRandomValues, Evidence.securityUse, violated, Facet.quality, and_assoc]
  | entropy => simp [Facet.meaning, entropy_iff, violated, Facet.quality, Quality.shortfall]
  | capacity => simp [Facet.meaning, space_iff, violated, Facet.quality, Quality.shortfall]

def inspect (f : Facet) (r : Report) (source sr rr : String) (p : Policy f.Rule) : Except Error (Evidence f) := do
  let obs ← observe r source sr rr p.toApproval
  let some rule := p.requirement | throw .missingRequirement
  if !(f.quality rule).supported then throw .unsupportedThreshold
  return ⟨obs, rule⟩

def assess (f r source sr rr p) := (inspect f r source sr rr p).map (violated f)

theorem positive_iff (f r source sr rr p) : assess f r source sr rr p = .ok true ↔
    ∃ e, inspect f r source sr rr p = .ok e ∧ f.meaning e :=
  CheckedAssessment.positive_iff _ _ _ (correct f)

theorem negative_iff (f r source sr rr p) : assess f r source sr rr p = .ok false ↔
    ∃ e, inspect f r source sr rr p = .ok e ∧ ¬ f.meaning e :=
  CheckedAssessment.negative_iff _ _ _ (correct f)

theorem error_iff (f r source sr rr p error) : assess f r source sr rr p = .error error ↔
    inspect f r source sr rr p = .error error := CheckedAssessment.error_iff _ _ _

end CWE.ReviewQueue
