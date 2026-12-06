import Vulnology.CWE.ObjectComparisonOperation

namespace CWE

structure StringComparison (Occurrence : Type u) (Entity : Type v)
    (Operator : Type w) (Result : Type x) where
  operation : AppliedComparison Occurrence Entity Operator Result
  areStrings : Occurrence → Entity → Entity → Prop
  approvedOperator : Occurrence → Operator → Prop

end CWE
