import Vulnology.CWE.OperatorApplication

/-! CWE-480, Base, Draft. An accidentally substituted operator changes
security-relevant logic. Wrong spelling or a merely different result is not
sufficient without the actual application and independently approved intent. -/
namespace CWE

abbrev IncorrectOperator (m : OperatorLogic Occurrence Operator OperandContext Result)
    (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ m.accidental occurrence ∧ m.securityRelevant occurrence ∧
    ∃ actual intended context result,
      m.applied occurrence actual context result ∧
      m.intended occurrence context intended ∧ actual ≠ intended ∧
      m.changesLogic occurrence context actual intended

theorem OperatorLogic.of_substitution {m : OperatorLogic S Op C R} {s : S} {a b : Op} {c : C} {r : R}
    (scope : m.inScope s) (accidental : m.accidental s) (relevant : m.securityRelevant s)
    (applied : m.applied s a c r) (intended : m.intended s c b) (different : a ≠ b)
    (changed : m.changesLogic s c a b) : IncorrectOperator m s :=
  ⟨scope, accidental, relevant, a, b, c, r, applied, intended, different, changed⟩

theorem intendedOperators_exclude_480
    {m : OperatorLogic Occurrence Operator OperandContext Result} {occurrence}
    (correct : ∀ actual intended context result, m.applied occurrence actual context result →
      m.intended occurrence context intended → actual = intended) :
    ¬ IncorrectOperator m occurrence := by
  rintro ⟨_, _, _, actual, intended, context, result, applied, expected, different, _⟩
  exact different (correct actual intended context result applied expected)

end CWE
