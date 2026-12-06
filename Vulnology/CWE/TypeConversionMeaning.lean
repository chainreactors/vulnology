import Vulnology.CWE.TypeConversionModel
import Vulnology.Mod.RepresentationTransformation

namespace CWE.TypeConversion

def representation (m : TypeConversion Request Source Result TypeTag)
    (output : Request → Result) (sourceMeaning : Request → Source → Meaning → Prop)
    (targetMeaning : Request → Result → Meaning → Prop) :
    RepresentationTransformation Request Source Result Meaning where
  transformation := {
    inScope := m.inScope
    input := m.source
    output := output
    performed := fun request source result =>
      m.executes request source (m.sourceType request) (m.targetType request) result
    required := m.calculation.correct }
  sourceMeaning := sourceMeaning
  targetMeaning := targetMeaning

theorem incorrectConversion_implies_nonEquivalent {m : TypeConversion Request Source Result TypeTag}
    {output : Request → Result} {sourceMeaning : Request → Source → Meaning → Prop}
    {targetMeaning : Request → Result → Meaning → Prop} {request}
    (bad : IncorrectTypeConversion m request)
    (observed : ∀ result, m.calculation.produced request result → result = output request)
    (sufficient : (∀ meaning, sourceMeaning request (m.source request) meaning ↔
      targetMeaning request (output request) meaning) → m.calculation.correct request (output request)) :
    NonEquivalentTransformation (m.representation output sourceMeaning targetMeaning) request := by
  obtain ⟨scope, _, result, produced, wrong⟩ := bad
  obtain rfl := observed result produced
  exact ⟨scope, produced, fun equivalent => wrong (sufficient equivalent)⟩

end CWE.TypeConversion
