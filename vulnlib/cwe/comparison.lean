/-! An actual comparison of the same two entities, with an independently
approved complete correctness contract. Correctness may include required
factors and operations, not just a coincidentally correct returned Boolean.
Scope, relevance, intended factors and actual factor evidence are approved
host interpretations. An absent observation cannot construct an execution. -/
namespace CWE

structure Comparison (Occurrence : Type u) (Entity : Type v) (Result : Type w) where
  inScope : Occurrence → Prop
  reached : Occurrence → Prop
  left : Occurrence → Entity
  right : Occurrence → Entity
  result : Occurrence → Option Result
  securityRelevant : Occurrence → Prop
  correct : Occurrence → Entity → Entity → Result → Prop

abbrev Comparison.Performed (m : Comparison Occurrence Entity Result)
    (occurrence : Occurrence) (result : Result) : Prop :=
  m.inScope occurrence ∧ m.reached occurrence ∧ m.result occurrence = some result

structure FactorComparison (Occurrence : Type u) (Entity : Type v)
    (Result : Type w) (Factor : Type x) where
  comparison : Comparison Occurrence Entity Result
  required : Occurrence → Factor → Prop
  permitted : Occurrence → Factor → Prop
  examined : Occurrence → Factor → Prop

abbrev FactorComparison.MultipleRequired (m : FactorComparison Occurrence Entity Result Factor)
    (occurrence : Occurrence) : Prop :=
  ∃ first second, first ≠ second ∧ m.required occurrence first ∧ m.required occurrence second

end CWE
