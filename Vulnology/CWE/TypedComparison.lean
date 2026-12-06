import Vulnology.CWE.Comparison

/-! Typed operands of the same actual comparison, after source-language
promotions/conversions. Compatibility is an independently approved operator-
and occurrence-specific contract, not merely type inequality or missing data. -/
namespace CWE

structure TypedComparison (Occurrence : Type u) (Entity : Type v)
    (Result : Type w) (TypeTag : Type x) where
  comparison : Comparison Occurrence Entity Result
  typeOf : Entity → TypeTag
  compatible : Occurrence → TypeTag → TypeTag → Prop

end CWE
