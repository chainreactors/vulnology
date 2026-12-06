import Vulnology.CWE.ObjectComparisonOperation

namespace CWE

structure ClassComparison (Occurrence : Type u) (Entity : Type v)
    (Operator : Type w) (Result : Type x) where
  operation : AppliedComparison Occurrence Entity Operator Result
  areClasses : Occurrence → Entity → Entity → Prop
  classNameOperator : Occurrence → Operator → Prop

end CWE
