import Vulnology.CWE.SearchStateDefinition
import Vulnology.CWE.SearchOrderBoundaries
import Vulnology.CWE.CriticalStateExposure
import Vulnology.CWE.SphereDefinitionLifecycle

namespace CWE.EditionBoundary

open SearchOrder SearchOrder.Examples

/-- Requests can reorder a search without saving the chosen sequence. -/
def transient : StoredState Unit (List Bool) Unit Unit Unit :=
  ⟨fun _ _ _ => False, fun _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => some false⟩

def membership (rule : Bool → Option Bool) : SphereDefinition Unit Unit Bool Unit Unit Unit :=
  ⟨fun _ _ => True, fun _ _ _ => True, fun _ c _ _ _ => rule c⟩

theorem transient_request : UntrustedSearchPath (pair rotating) author glossary () ∧
    ¬ ExternalControlOfCriticalStateData transient () :=
  transient_path mutable_order (fun _ _ => id)

theorem stable_membership : UntrustedSearchPath (pair rotating) author glossary () ∧
    ¬ ExternalInfluenceOfSphereDefinition (membership (fun _ => some true)) () :=
  unchanged_members mutable_order (fun _ _ _ _ _ _ _ _ _ => rfl)

/-- Reach at the storage location can exist independently of what the
product supplies to its readers. -/
def publicState : StoredState Unit Unit Unit Unit Unit :=
  ⟨fun _ _ _ => True, fun _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => some false⟩

def unpublished : ControlSphereExposure Unit Unit Unit Unit Unit :=
  ⟨fun _ _ _ _ _ => False, fun _ _ _ _ _ => some false⟩

theorem accessible_storage : ExternalControlOfCriticalStateData publicState () ∧
    ¬ ExposureOfResourceToWrongSphere unpublished () :=
  StoredState.read_without_provision ⟨(),(),(),(),trivial,trivial,trivial,rfl⟩ (fun _ _ _ _ => id)

/-- Both configuration choices are feasible and alter access. Each
transition still preserves the reviewed lifecycle invariant. -/
def maintained : ResourceProtocol Unit Unit Unit :=
  ⟨fun _ _ _ => True, fun _ _ => True, fun _ _ => True⟩

theorem controlled_lifetime : ExternalInfluenceOfSphereDefinition (membership some) () ∧
    ¬ ImproperResourceControl maintained () :=
  SphereDefinition.preserved_lifecycle
    ⟨(),false,true,(),(),(),trivial,trivial,trivial,false,true,rfl,rfl,by decide⟩
    (fun _ _ => trivial) (fun _ _ _ _ safe => safe)

end CWE.EditionBoundary
