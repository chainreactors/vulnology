import Vulnology.CWE.Comparison

/-! The operator actually applied in the same reached comparison. This evidence
is independent of reports, operator spelling and any language's default rules. -/
namespace CWE

structure AppliedComparison (Occurrence : Type u) (Entity : Type v)
    (Operator : Type w) (Result : Type x) where
  comparison : Comparison Occurrence Entity Result
  actualApply : Occurrence → Entity → Entity → Operator → Result → Prop

abbrev AppliedComparison.Applied (m : AppliedComparison Occurrence Entity Operator Result)
    (occurrence : Occurrence) (operator : Operator) (result : Result) : Prop :=
  m.comparison.Performed occurrence result ∧
    m.actualApply occurrence (m.comparison.left occurrence) (m.comparison.right occurrence) operator result

end CWE
