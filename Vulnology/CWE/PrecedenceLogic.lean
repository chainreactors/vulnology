import Vulnology.CWE.OperatorApplicationModel

/-! A whole parsed expression is a compound operator application. The approved
host supplies parser precedence, intended grouping and semantic equivalence
over its admissible inputs. Tree inequality alone does not change logic. -/
namespace CWE

structure PrecedenceLogic (Occurrence : Type u) (Tree : Type v) (OperandContext : Type w) (Result : Type x) extends
    OperatorApplication Occurrence Tree OperandContext Result where
  fromPrecedence : Occurrence → Tree → Prop
  regroups : Occurrence → Tree → Tree → Prop
  changesLogic : Occurrence → OperandContext → Tree → Tree → Prop

def OperatorPrecedenceLogicError (m : PrecedenceLogic Occurrence Tree OperandContext Result) (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ ∃ actual intended context result,
    m.applied occurrence actual context result ∧ m.intended occurrence context intended ∧
      m.fromPrecedence occurrence actual ∧ m.regroups occurrence actual intended ∧ actual ≠ intended ∧
      m.changesLogic occurrence context actual intended

theorem unchangedLogic_excludes_precedenceError
    {m : PrecedenceLogic Occurrence Tree OperandContext Result} {occurrence}
    (same : ∀ actual intended context result, m.applied occurrence actual context result →
      m.intended occurrence context intended → ¬ m.changesLogic occurrence context actual intended) :
    ¬ OperatorPrecedenceLogicError m occurrence := by
  rintro ⟨_, actual, intended, context, result, applied, expected, _, _, _, changed⟩
  exact same actual intended context result applied expected changed

theorem nonRegrouping_excludes_precedenceError
    {m : PrecedenceLogic Occurrence Tree OperandContext Result} {occurrence}
    (differentExpression : ∀ actual intended context result, m.applied occurrence actual context result →
      m.intended occurrence context intended → ¬ m.regroups occurrence actual intended) :
    ¬ OperatorPrecedenceLogicError m occurrence := by
  rintro ⟨_, actual, intended, context, result, applied, expected, _, sameExpression, _, _⟩
  exact differentExpression actual intended context result applied expected sameExpression

end CWE
