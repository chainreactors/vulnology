import Vulnology.CWE.OperatorApplicationCWE480

/-! CWE-481, Variant, Draft. Actual assignment where the intended operation is
comparison; no already-exploited security effect is added to the description. -/
namespace CWE

abbrev AssignmentInsteadOfComparison
    (m : OperatorApplication Occurrence Operator OperandContext Result) (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ ∃ actual intended context result,
    m.applied occurrence actual context result ∧ m.intended occurrence context intended ∧
    m.role actual = .assignment ∧ m.role intended = .comparison

theorem intendedRoles_exclude_481
    {m : OperatorApplication Occurrence Operator OperandContext Result} {occurrence}
    (same : ∀ actual intended context result, m.applied occurrence actual context result →
      m.intended occurrence context intended → m.role actual = m.role intended) :
    ¬ AssignmentInsteadOfComparison m occurrence := by
  rintro ⟨_, actual, intended, context, result, applied, expected, assignment, comparison⟩
  have roles := same actual intended context result applied expected
  rw [assignment, comparison] at roles
  cases roles

end CWE
