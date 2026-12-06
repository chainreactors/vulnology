import Vulnology.Theories.Material

namespace CWE.ShortCircuit

/-- Operand identities refer to occurrences in one conditional. A product
effect belongs to a feasible run which actually evaluates that occurrence. -/
structure Condition (Site Run Effect : Type) where
  leading : Site
  later : List Site
  feasible : Run → Prop
  evaluates : Run → Site → Prop
  produces : Run → Site → Effect → Prop

def Condition.effectful (m : Condition S R E) (s : S) :=
  s ∈ m.later ∧ s ≠ m.leading ∧ ∃ r e, m.feasible r ∧ m.evaluates r s ∧ m.produces r s e

end CWE.ShortCircuit

namespace CWE

def IncorrectShortCircuitEvaluation (m : ShortCircuit.Condition S R E) := ∃ site, m.effectful site

namespace ShortCircuit

inductive Operator where | conjunction | disjunction deriving DecidableEq

def Operator.stops (op : Operator) (leading : Bool) : Bool :=
  match op with | .conjunction => !leading | .disjunction => leading

inductive Location where | left | right | showBranch | holdBranch deriving DecidableEq, Lean.FromJson

structure Trial where
  input : Bool × Bool
  rightValue : Option Bool
  leftChanged : Bool
  rightChanged : Bool
  nextSite : Location
  deriving DecidableEq

structure Observation where
  operator : Operator
  trials : List Trial

def Observation.model (b : Observation) : Condition Location Trial Unit where
  leading := .left
  later := [.right]
  feasible t := t ∈ b.trials
  evaluates t site := site = .left ∨ (site = .right ∧ t.rightValue.isSome = true)
  produces t site _ := (site = .left ∧ t.leftChanged = true) ∨ (site = .right ∧ t.rightChanged = true)

def Observation.meaning (b : Observation) := IncorrectShortCircuitEvaluation b.model

theorem Observation.meaning_iff (b : Observation) : b.meaning ↔
    ∃ t ∈ b.trials, t.rightValue.isSome = true ∧ t.rightChanged = true := by
  constructor
  · rintro ⟨site,member,_,t,_,feasible,read,write⟩
    have right : site = .right := by simpa [model] using member
    subst site
    exact ⟨t,feasible,by simpa [model] using read,by simpa [model] using write⟩
  · rintro ⟨t,feasible,read,write⟩
    exact ⟨.right,by simp [Observation.model],by simp [Observation.model],t,(),feasible,Or.inr ⟨rfl,read⟩,Or.inr ⟨rfl,write⟩⟩

instance (b : Observation) : Decidable b.meaning := decidable_of_iff _ b.meaning_iff.symm

/-- A normal-case assumption is independent of the admissible input space. -/
def Observation.masked (b : Observation) (normal : Bool) :=
  b.operator.stops normal = true ∧ ∃ t ∈ b.trials, t.input.1 = normal ∧ t.rightValue = none

instance (b : Observation) (normal : Bool) : Decidable (b.masked normal) := by unfold Observation.masked; infer_instance

/-- To establish a missed logic error, the selected run evaluates the later
operand differently from its independently specified result, all reviewed
test inputs skip that operand, and the review explicitly did not flag it. -/
def Observation.missed (b : Observation) (normal : Bool) (tested : List (Bool × Bool))
    (selected : Trial) (expected flagged : Bool) :=
  b.masked normal ∧ selected ∈ b.trials ∧ selected.rightValue = some (!expected) ∧
  (∀ t ∈ b.trials, t.input ∈ tested → t.rightValue = none) ∧ flagged = false

instance (b : Observation) (n : Bool) (tested : List (Bool × Bool)) (t : Trial) (e f : Bool) :
    Decidable (b.missed n tested t e f) := by unfold Observation.missed; infer_instance

end ShortCircuit
end CWE
