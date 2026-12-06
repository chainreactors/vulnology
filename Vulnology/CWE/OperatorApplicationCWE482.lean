import Vulnology.CWE.OperatorApplicationCWE481

/-! CWE-482, Variant, Draft. Actual comparison where assignment was intended.
A comparison's value can coincide with the intended expression's value while
its operator and state effects still differ. -/
namespace CWE

abbrev ComparisonInsteadOfAssignment
    (m : OperatorApplication Occurrence Operator OperandContext Result) (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ ∃ actual intended context result,
    m.applied occurrence actual context result ∧ m.intended occurrence context intended ∧
    m.role actual = .comparison ∧ m.role intended = .assignment

theorem intendedRoles_exclude_482
    {m : OperatorApplication Occurrence Operator OperandContext Result} {occurrence}
    (same : ∀ actual intended context result, m.applied occurrence actual context result →
      m.intended occurrence context intended → m.role actual = m.role intended) :
    ¬ ComparisonInsteadOfAssignment m occurrence := by
  rintro ⟨_, actual, intended, context, result, applied, expected, comparison, assignment⟩
  have roles := same actual intended context result applied expected
  rw [comparison, assignment] at roles
  cases roles

end CWE
