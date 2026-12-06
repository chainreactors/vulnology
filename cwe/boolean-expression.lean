/-! A single source expression must have a successful, unique evaluation on
every input of a nonempty independently approved domain. One observed Boolean
or an empty domain cannot establish a universal expression property. -/
namespace CWE

structure BooleanExpressionEvaluation (Occurrence : Type u) (Input : Type v)
    (Expression : Type w) where
  inScope : Occurrence → Prop
  sourceExpression : Occurrence → Expression → Prop
  approvedInput : Occurrence → Input → Prop
  evaluates : Occurrence → Expression → Input → Bool → Prop

def ExpressionAlwaysEvaluatesTo
    (m : BooleanExpressionEvaluation Occurrence Input Expression)
    (occurrence : Occurrence) (value : Bool) : Prop :=
  m.inScope occurrence ∧ ∃ expression,
    m.sourceExpression occurrence expression ∧
    (∃ input, m.approvedInput occurrence input) ∧
    ∀ input, m.approvedInput occurrence input →
      m.evaluates occurrence expression input value ∧
      ∀ actual, m.evaluates occurrence expression input actual → actual = value

abbrev ExpressionAlwaysFalse (m : BooleanExpressionEvaluation Occurrence Input Expression)
    (occurrence : Occurrence) : Prop := ExpressionAlwaysEvaluatesTo m occurrence false

abbrev ExpressionAlwaysTrue (m : BooleanExpressionEvaluation Occurrence Input Expression)
    (occurrence : Occurrence) : Prop := ExpressionAlwaysEvaluatesTo m occurrence true

theorem always_true_and_false_exclusive
    {m : BooleanExpressionEvaluation Occurrence Input Expression}
    (singleSource : ∀ occurrence first second,
      m.sourceExpression occurrence first → m.sourceExpression occurrence second → first = second)
    (occurrence : Occurrence) :
    ¬ (ExpressionAlwaysTrue m occurrence ∧ ExpressionAlwaysFalse m occurrence) := by
  rintro ⟨⟨_, expression, source, ⟨input, approved⟩, yes⟩,
    ⟨_, other, otherSource, _, no⟩⟩
  have same := singleSource occurrence expression other source otherSource
  subst other
  have impossible := (yes input approved).2 false (no input approved).1
  cases impossible

theorem empty_domain_excludes_always
    {m : BooleanExpressionEvaluation Occurrence Input Expression}
    (empty : ∀ input, ¬ m.approvedInput occurrence input) (value : Bool) :
    ¬ ExpressionAlwaysEvaluatesTo m occurrence value := by
  rintro ⟨_, _, _, ⟨input, approved⟩, _⟩
  exact empty input approved

theorem failed_input_excludes_always
    {m : BooleanExpressionEvaluation Occurrence Input Expression}
    (approved : m.approvedInput occurrence input)
    (failed : ∀ expression, m.sourceExpression occurrence expression →
      ∀ value, ¬ m.evaluates occurrence expression input value) (value : Bool) :
    ¬ ExpressionAlwaysEvaluatesTo m occurrence value := by
  rintro ⟨_,expression,source,_,uniform⟩
  exact failed expression source value (uniform input approved).1

end CWE
