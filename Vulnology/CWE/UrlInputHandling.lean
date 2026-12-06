import Vulnology.CWE.CalculationCore

/-! The complete approved correctness contract is specifically the handling
of this received URL representation. It is independent of a particular
decoder implementation, so incorrect omission, rejection or interpretation
can be represented without inventing a completed conversion. -/
namespace CWE

structure UrlInputHandling (Request : Type u) (Source : Type v) (Behavior : Type w) where
  calculation : Calculation Request Behavior
  source : Request → Source
  received : Request → Source → Prop
  urlEncoded : Source → Prop

end CWE
