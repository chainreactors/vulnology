import Vulnology.CWE.SearchOrderPair
import Vulnology.CWE.SearchOrderExposure

namespace CWE.SearchOrder.Examples

def rotating (b : Bool) := [b, !b]
def fixed (_ : Bool) := [false,true]
def author := supplier True (fun _ => True)
def glossary := target True (fun c => some (c, ())) (fun l _ => l = true)
def editing := elements (fun p => p = [false,true]) (fun l => l = true) (fun _ => some false)
def approved : ControlSphereExposure Unit Unit Unit Bool Unit := ⟨fun _ _ _ _ _ => True, fun _ _ _ _ _ => some true⟩

theorem mutable_order : UntrustedSearchPath (pair rotating) author glossary () := by
  apply (pair_external ..).mpr
  exact ⟨trivial,trivial,trivial,trivial,by decide,Or.inr ⟨by decide,rfl⟩⟩

theorem fixed_element : UncontrolledSearchPathElement (pair fixed) editing () := by
  exact ⟨false,_,rfl,rfl,true,by decide,(),rfl,rfl⟩

theorem distinct_controls : UncontrolledSearchPathElement (pair fixed) editing () ∧
    ¬ UntrustedSearchPath (pair fixed) author glossary () :=
  ⟨fixed_element, fixed_excludes_external (m := pair fixed) (o := ()) [false,true]
    (fun _ _ h => (Option.some.inj h).symm) author glossary⟩

theorem path_without_exposure : UntrustedSearchPath (pair rotating) author glossary () ∧
    ¬ ExposureOfResourceToWrongSphere approved () :=
  ⟨mutable_order, approved_actual_provision_excludes_668 (fun _ _ _ _ _ => rfl)⟩

theorem element_without_exposure : UncontrolledSearchPathElement (pair fixed) editing () ∧
    ¬ ExposureOfResourceToWrongSphere approved () :=
  ⟨fixed_element, approved_actual_provision_excludes_668 (fun _ _ _ _ _ => rfl)⟩

end CWE.SearchOrder.Examples
