import Vulnology.CWE.ArchitectureLayers

namespace CWE

/-- The actual number of distinct declared horizontal layers is outside the
inclusive range approved for this product. -/
def ArchitectureWithNumberOfHorizontalLayersOutsideOfExpectedRange
    (architecture : ArchitectureLayers.Manifest Layer Control)
    (approved : ArchitectureLayers.ApprovedRange) : Prop :=
  architecture.horizontal.length < approved.minimum ∨ approved.maximum < architecture.horizontal.length

instance (architecture : ArchitectureLayers.Manifest Layer Control) (approved : ArchitectureLayers.ApprovedRange) :
    Decidable (ArchitectureWithNumberOfHorizontalLayersOutsideOfExpectedRange architecture approved) := by
  unfold ArchitectureWithNumberOfHorizontalLayersOutsideOfExpectedRange
  infer_instance

end CWE
