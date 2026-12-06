import Vulnology.CWE.PythonFullmatchObservation
import Vulnology.CWE.RegularExpressionMatching
import Vulnology.Theories.CheckedAssessment

namespace CWE.PythonFullmatch

abbrev Evidence.meaning (e : Evidence) :=
  OverlyRestrictiveRegularExpression
    (RegularExpressionMatching.observed e.pattern e.input (some e.matched) (· ∈ e.intended)) ()

def Evidence.missed (e : Evidence) := !e.matched && e.intended.contains e.input

theorem Evidence.correct (e : Evidence) : e.missed = true ↔ e.meaning := by
  unfold meaning
  rw [observed_restrictive_iff]
  cases h : e.matched <;> simp [missed, h]

def assess (r s sr rr a) := (inspect r s sr rr a).map Evidence.missed

theorem positive_iff (r s sr rr a) : assess r s sr rr a = .ok true ↔
    ∃ e, inspect r s sr rr a = .ok e ∧ e.meaning := CheckedAssessment.positive_iff _ _ _ Evidence.correct

theorem negative_iff (r s sr rr a) : assess r s sr rr a = .ok false ↔
    ∃ e, inspect r s sr rr a = .ok e ∧ ¬ e.meaning := CheckedAssessment.negative_iff _ _ _ Evidence.correct

theorem error_iff (r s sr rr a reason) : assess r s sr rr a = .error reason ↔
    inspect r s sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.PythonFullmatch
