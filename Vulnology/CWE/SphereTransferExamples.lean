import Vulnology.CWE.SphereTransferLifecycle

namespace CWE.SphereTransferExamples

def transfer (resource : R) (intended : Bool) : SphereTransfer Bool Unit R Unit where
  product := true
  origin := false
  destination := true
  crossed setting := setting = resource
  control := {
    provided := fun delivered sphere _ setting _ => delivered = true ∧ sphere = true ∧ setting = resource
    intended := fun _ _ _ _ _ => some intended
  }

def lifetime : ResourceProtocol Unit Unit Bool :=
  ⟨fun _ _ _ => True,fun _ _ => True,fun _ _ => True⟩

theorem controlled_lifetime : IncorrectResourceTransferBetweenSpheres (transfer true false) ∧
    ¬ ImproperResourceControl lifetime () := by
  refine ⟨⟨⟨by decide,Or.inr rfl⟩,true,(),true,(),rfl,?_,⟨rfl,rfl,rfl⟩,rfl⟩,?_⟩
  · intro h
    cases h.1
  · exact resourceInvariant_excludes_improperResourceControl lifetime (fun _ _ => trivial) (fun _ _ _ _ safe => safe)

end CWE.SphereTransferExamples
