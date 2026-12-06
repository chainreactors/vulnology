import Vulnology.CWE.NeutralizationExamples

/-! Handling invalid structure is distinct from validation and successful
exploitation. The specification defines well-formed input/wire pairs; actual
produced and interpreted results are checked against the approved handling
intent, which can permit rejection. No special-element or user-control premise
is imposed on this general structural model. -/
namespace CWE

structure SyntaxHandling (Input : Type u) (Wire : Type v) (Meaning : Type w) where
  flow : MessageFlow Input Wire Meaning
  received : Input → Prop
  wellFormed : Input → Wire → Prop
  intended : Input → Option Meaning → Prop

end CWE
