import Vulnology.CWE.CWE1044HorizontalLayerCount

namespace CWE

/-- An actual invocation targets a horizontal layer deeper than its caller's
adjacent layer. Calls to vertical utilities cannot satisfy this relation. -/
def InvocationOfControlElementAtUnnecessarilyDeepHorizontalLayer [DecidableEq Layer] [DecidableEq Control]
    (architecture : ArchitectureLayers.Manifest Layer Control) : Prop :=
  architecture.calls.any (fun (caller, callee) => architecture.skipsLayer caller callee == some true) = true

instance [DecidableEq Layer] [DecidableEq Control] (architecture : ArchitectureLayers.Manifest Layer Control) :
    Decidable (InvocationOfControlElementAtUnnecessarilyDeepHorizontalLayer architecture) := by
  unfold InvocationOfControlElementAtUnnecessarilyDeepHorizontalLayer
  infer_instance

end CWE
