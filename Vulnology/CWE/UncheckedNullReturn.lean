import Vulnology.CWE.NullPointerModel
import Vulnology.Mod.ReturnValueCheck
import Vulnology.Theories.EventOrder

/-! Reuse the existing return-check contract. A NULL-return chain also needs
an actual possibly failing invocation, the actual failure/returned NULL, a
strictly later real dereference and an independently proved source edge from
THIS returned value to THIS use. Equal NULL values alone establish no flow. -/
namespace CWE

structure NullReturnChain (Call : Type u) (Site : Type v) (Pointer : Type w) (Moment : Type x) where
  returns : ReturnValueCheck Call Pointer
  dereference : PointerDereference Site Pointer
  order : EventOrder.Strict Moment
  invoked : Call → Prop
  canFailWithNull : Call → Prop
  failed : Call → Prop
  callAt : Call → Moment → Prop
  dereferenceAt : Site → Moment → Prop
  flows : Call → Pointer → Site → Prop

end CWE
