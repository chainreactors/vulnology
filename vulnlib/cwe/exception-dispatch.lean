/-! A thrown exception occurrence and actual catch dispatch in the same call.
Catch availability alone is not a catch. Call includes the active stack and
propagation boundary; a caller that catches a propagated exception is included
when that caller belongs to the approved boundary. -/
namespace CWE

structure ExceptionDispatch (Call : Type u) (Exception : Type v) where
  inScope : Call → Prop
  thrown : Call → Option Exception
  caught : Call → Exception → Prop

end CWE
