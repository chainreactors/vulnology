import Vulnology.CWE.WebFunctionalityImport
import Vulnology.CWE.IncludedFunctionalityTransfer

namespace CWE.IncludedFunctionalityExamples

def use : ComponentInclusion Unit Unit := ⟨(),(),True⟩

def policy (allowed : Bool) : FunctionalityPolicy Unit Unit :=
  ⟨fun _ => True,fun _ _ => some allowed⟩

def embedded : WebFunctionality Unit Unit Bool :=
  ⟨true,fun _ => false,fun _ _ realm => realm = true,fun _ _ => some false⟩

/-- A supplier untrusted as a principal can still be approved for the
specific component. Domain difference alone does not establish this policy. -/
theorem approved_source : InclusionOfWebFunctionalityFromUntrustedSource use embedded ∧
    ¬ InclusionOfFunctionalityFromUntrustedControlSphere use (policy true) :=
  ⟨⟨trivial,by decide,rfl,rfl⟩,FunctionalityPolicy.approved rfl⟩

def confined : SphereTransfer Bool Unit Unit Unit where
  product := true
  origin := false
  destination := true
  crossed _ := True
  control := {
    provided := fun _ _ _ _ _ => False
    intended := fun _ _ _ _ _ => some false
  }

/-- Import and execution can occur inside a confined environment that grants
no authority over the component to the supplier in the receiving sphere. -/
theorem confined_import : InclusionOfFunctionalityFromUntrustedControlSphere use (policy false) ∧
    ¬ IncorrectResourceTransferBetweenSpheres confined :=
  ⟨⟨trivial,trivial,rfl⟩,SphereTransfer.no_new_control (fun _ _ _ _ _ granted => granted.elim)⟩

end CWE.IncludedFunctionalityExamples
