import Vulnology.CWE.CWE1176InefficientCpuComputation
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.CPUComparison

/-- A pair of implementations for one workload. Eligibility is known. A CPU
measurement can still be absent for either implementation. -/
structure Observation where
  ran : Bool
  available : Bool
  suitable : Bool
  actualCost : Option Nat
  alternativeCost : Option Nat

inductive Failure where
  | missingActualCost | missingAlternativeCost
  deriving DecidableEq

def measuredCosts (actual alternative : Option Nat) : Except Failure (Nat × Nat) := do
  let x ← CheckedInput.require .missingActualCost actual
  let y ← CheckedInput.require .missingAlternativeCost alternative
  return (x, y)

def Observation.assess (o : Observation) : Except Failure Bool := do
  if !(o.ran && o.available && o.suitable) then return false
  let (actual, alternative) ← measuredCosts o.actualCost o.alternativeCost
  return decide (alternative < actual)

def Observation.execute (o : Observation) (occurrence : Nat) (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id occurrence o.assess history

/-- Only the known measurements constrain the mathematical costs. -/
def Observation.compatible (o : Observation) (actual alternative : Nat) : Prop :=
  (o.actualCost = none ∨ o.actualCost = some actual) ∧
  (o.alternativeCost = none ∨ o.alternativeCost = some alternative)

/-- Every successful decision agrees with every complete cost model consistent
with this observation, including decisions that do not need cost measurements. -/
theorem Observation.sound {o : Observation} {verdict : Bool} (actual alternative : Nat)
    (compatible : o.compatible actual alternative) (result : o.assess = .ok verdict) :
    verdict = true ↔ InefficientCPUComputation
      (CPUComputation.comparison o.ran o.available o.suitable actual alternative) () false := by
  rw [CPUComputation.comparison_iff]
  by_cases eligible : o.ran = true ∧ o.available = true ∧ o.suitable = true
  · obtain ⟨r, a, s⟩ := eligible
    cases x : o.actualCost <;> cases y : o.alternativeCost <;>
      simp_all [Observation.assess, Observation.compatible, measuredCosts, CheckedInput.require, bind, Except.bind, pure, Except.pure]
    simp [← result]
  · have ineligible : (o.ran && o.available && o.suitable) = false := by
      apply Bool.eq_false_iff.mpr
      simpa [Bool.and_eq_true, and_assoc] using eligible
    simp [Observation.assess, ineligible, pure, Except.pure] at result
    subst verdict
    simp only [Bool.false_eq_true, false_iff]
    exact fun ⟨r, a, s, _⟩ => eligible ⟨r, a, s⟩

end CWE.CPUComparison
