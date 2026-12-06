import Vulnology.CWE.HumanChallenge
import Vulnology.CWE.ChanceComparison
import Vulnology.Theories.CheckedInput

namespace CWE.HumanChallenge
open FiniteRandomness

/-- Each scope identifies the issued challenge revision, machine population
and information available before answering. Budget counts answer submissions. -/
structure Scope where
  revision : Nat
  population : Nat
  observation : Nat
  budget : Nat
  deriving DecidableEq, Repr

structure Study where
  scope : Scope
  method : Method
  /-- Independently established success probability up to the stated budget,
  for the specified non-human population using this method. -/
  chance : Concentration

inductive AuditError where
  | invalidLimit | differentScope | differentMethod | invalidChance
  | missingGuessing | missingRecognition | missingBoth
  deriving DecidableEq, Repr

def validChance (x : Concentration) : Bool :=
  decide (0 < x.denominator ∧ x.numerator ≤ x.denominator)

def assessMethod (scope : Scope) (method : Method) (limit : Concentration) (study : Study) : Except AuditError Bool := do
  if !validChance limit then throw .invalidLimit
  if study.scope ≠ scope then throw .differentScope
  if study.method ≠ method then throw .differentMethod
  if !validChance study.chance then throw .invalidChance
  return decide (limit.lessThan study.chance)

/-- One sufficient capability witnesses the disjunction. A negative conclusion
requires two separately reviewed, in-scope results. -/
def alternativesResult (guess recognition : Option Bool) : Except AuditError Bool :=
  match guess, recognition with
  | some true, _ | _, some true => .ok true
  | some false, some false => .ok false
  | none, none => .error .missingBoth
  | none, some false => .error .missingGuessing
  | some false, none => .error .missingRecognition

theorem alternatives_positive (g r : Option Bool) :
    alternativesResult g r = .ok true ↔ g = some true ∨ r = some true := by
  rcases g with _ | (_ | _) <;> rcases r with _ | (_ | _) <;> simp [alternativesResult]

theorem alternatives_negative (g r : Option Bool) :
    alternativesResult g r = .ok false ↔ g = some false ∧ r = some false := by
  rcases g with _ | (_ | _) <;> rcases r with _ | (_ | _) <;> simp [alternativesResult]

def measuredUse (scope : Scope) (g r : Option Bool) : Use Unit Scope Unit Bool where
  applied _ := some scope
  separatesHuman _ c := c = scope
  nonHuman _ := True
  budget _ c := c.budget
  capability _ _ _ := {
    measured := fun (method, cost) value => cost = scope.budget ∧
      (match method with | .guessing => g | .recognition => r) = some value,
    exceeds := fun v => v = true
  }

theorem measured_iff (scope : Scope) (g r : Option Bool) :
    GuessableCaptcha (measuredUse scope g r) () ↔ g = some true ∨ r = some true := by
  constructor
  · rintro ⟨c, _, method, n, used, _, _, _, value, ⟨_, found⟩, yes⟩
    change value = true at yes
    subst value
    cases method with
    | guessing => exact Or.inl found
    | recognition => exact Or.inr found
  · rintro (found | found)
    · exact ⟨scope, (), .guessing, scope.budget, rfl, rfl, trivial, Nat.le_refl _, true, ⟨rfl, found⟩, rfl⟩
    · exact ⟨scope, (), .recognition, scope.budget, rfl, rfl, trivial, Nat.le_refl _, true, ⟨rfl, found⟩, rfl⟩

end CWE.HumanChallenge
