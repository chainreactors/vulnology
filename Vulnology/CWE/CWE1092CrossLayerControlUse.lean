import Vulnology.CWE.CWE1054DeepHorizontalInvocation

namespace CWE

/-- Distinct architectural layers actually invoke the same control identity.
Repeated calls from the same layer do not constitute cross-layer use. -/
def UseOfSameInvokableControlElementInMultipleArchitecturalLayers [DecidableEq Layer] [DecidableEq Control]
    (architecture : ArchitectureLayers.Manifest Layer Control) : Prop :=
  architecture.calls.any (fun first => architecture.calls.any (fun second => architecture.reusedControl first second == some true)) = true

instance [DecidableEq Layer] [DecidableEq Control] (architecture : ArchitectureLayers.Manifest Layer Control) :
    Decidable (UseOfSameInvokableControlElementInMultipleArchitecturalLayers architecture) := by
  unfold UseOfSameInvokableControlElementInMultipleArchitecturalLayers
  infer_instance

end CWE
