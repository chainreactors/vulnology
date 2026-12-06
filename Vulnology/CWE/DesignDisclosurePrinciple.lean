import Vulnology.CWE.DesignDisclosure
import Vulnology.CWE.SecureDesignPrinciples

namespace CWE.DesignDisclosure

/-- The approved open-design principle requires that designated mechanisms
retain protection when their design is known. Its check compares the reviewed
requirement with the observed result, independently of how the baseline behaved. -/
def principle (required retains : A → Bool) : Conventions.Rule A Unit Empty :=
  Conventions.reportedRule "open-design" .general fun artifact => if required artifact && !retains artifact then [()] else []

theorem review_iff (required retains : A → Bool) (a : A) :
    SecureDesign.underPrinciple (principle required retains) a ↔ required a = true ∧ retains a = false := by
  rw [principle, SecureDesign.reported_iff]
  cases h : required a <;> cases q : retains a <;> simp [h,q]

theorem to_design {P T C D A : Type} [DecidableEq D] {m : DesignDisclosure P T C D} {w : DesignKnowledge P D}
    {t : T} {c : C} {d : D} {a : A} {required retains : A → Bool}
    (bad : RelianceOnSecurityThroughObscurity m w t c d) (scope : required a = true)
    (binding : retains a = true ↔ m.protection.sufficient c (w.disclose d) t) :
    SecureDesign.underPrinciple (principle required retains) a := by
  apply (review_iff _ _ _).mpr
  refine ⟨scope,?_⟩
  cases h : retains a
  · rfl
  · exact False.elim (bad.lostAfter (binding.mp h))

end CWE.DesignDisclosure
