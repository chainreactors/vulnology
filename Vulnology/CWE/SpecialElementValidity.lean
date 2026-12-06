import Vulnology.CWE.NeutralizationExamples

/-! Grammar validity is separate from intended interpretation. A separator can
change an intended data value while remaining legal in the downstream grammar.
The invalid-use witness must describe the same produced and interpreted wire. -/
namespace CWE

structure SpecialElementValidity (Input : Type u) (Wire : Type v) (Meaning : Type w) where
  elements : SpecialElementFlow Input Wire Meaning
  invalidUse : Input → Wire → Option Meaning → Prop

end CWE
