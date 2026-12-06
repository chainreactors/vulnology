import Vulnology.CWE.CWE682IncorrectCalculation

/-! A complete, independently approved conversion contract over the SAME
actual source, source/target types and result. Result may include the complete
post-conversion resource/object state, explicit rejection or a known undefined
outcome. Unknown observation is not an execution result. `executes` must come
from actual operation semantics, not a report's converted/produced label. -/
namespace CWE

structure TypeConversion (Request : Type u) (Source : Type v) (Result : Type w) (TypeTag : Type x) where
  inScope : Request → Prop
  source : Request → Source
  sourceType : Request → TypeTag
  targetType : Request → TypeTag
  executes : Request → Source → TypeTag → TypeTag → Result → Prop
  contract : Request → Source → TypeTag → TypeTag → Result → Prop
  consumed : Request → Result → SensitiveUse → Prop

/-- Reuse the existing calculation/result-use vocabulary without replacing a
conversion contract by numeric accuracy or by a union of implemented leaves. -/
abbrev TypeConversion.calculation (m : TypeConversion Request Source Result TypeTag) :
    Calculation Request Result where
  inScope := m.inScope
  produced := fun request result =>
    m.executes request (m.source request) (m.sourceType request) (m.targetType request) result
  correct := fun request result =>
    m.contract request (m.source request) (m.sourceType request) (m.targetType request) result
  consumed := m.consumed


end CWE
