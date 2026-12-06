import Vulnology.CWE.ObjectComparisonOperation

namespace CWE

structure ObjectComparison (Occurrence : Type u) (Entity : Type v)
    (Operator : Type w) (Result : Type x) where
  operation : AppliedComparison Occurrence Entity Operator Result
  contentsRequired : Occurrence → Prop
  equivalentContents : Occurrence → Entity → Entity → Prop
  referenceOperator : Occurrence → Operator → Prop
  detectsEquivalent : Occurrence → Result → Prop

end CWE
