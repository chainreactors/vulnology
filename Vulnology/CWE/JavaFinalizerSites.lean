import Vulnology.CWE.JavaCallSites
import Vulnology.CWE.ExplicitFinalization
import Vulnology.Theories.CheckedAssessment

namespace CWE.JavaObjectMethod.Finalizers

abbrev Call := Calls.Call
abbrev Report := Calls.Report

def inspect (r : Report) (source sr rr : String) (a : Option Approval) : Except Error (FinalizerCalls Nat) := do
  let calls ← r.checked "witness-java-finalizer/1" source sr rr a
  return ⟨r.method.role == .finalizer, (calls.filter (·.target.role == .finalizer)).map (·.site)⟩

private def test (e : FinalizerCalls Nat) := !e.externalSites.isEmpty

private theorem correct (e : FinalizerCalls Nat) : test e = true ↔ ExplicitCallToFinalize e := by
  rw [← e.external_iff]
  cases h : e.externalSites <;> simp [test, h]

def assess (r source sr rr a) := (inspect r source sr rr a).map test

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ExplicitCallToFinalize e := CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ ExplicitCallToFinalize e := CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.JavaObjectMethod.Finalizers
