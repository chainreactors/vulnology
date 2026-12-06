import Vulnology.CWE.CWE695LowLevelFunctionality
import Vulnology.CWE.InputValidationProperties
import Vulnology.CWE.JniBoundary

namespace CWE.JNI

structure Observation where
  declared : Bool
  entered : Bool
  foreign : Bool
  downstream : Bool
  reachable : Bool

def Observation.model (v : Observation) : Model Unit Unit Unit Unit Unit :=
  ⟨fun _ => v.declared, fun _ _ => v.entered, fun _ => v.foreign, fun _ _ => v.downstream,
    fun _ _ _ => v.reachable⟩

def use : ProhibitedCode.Use Unit Unit Unit := ⟨(),(),()⟩

theorem Observation.decision (v : Observation) :
    DirectUseOfUnsafeJNI v.model () use ↔ v.declared ∧ v.entered ∧ v.foreign ∧ v.downstream ∧ v.reachable := by
  simp [DirectUseOfUnsafeJNI, crosses, Observation.model, and_assoc]

instance (v : Observation) : Decidable (DirectUseOfUnsafeJNI v.model () use) :=
  decidable_of_iff _ v.decision.symm

def exposed : Observation := ⟨true,true,true,true,true⟩
def safeCall : Observation := { exposed with downstream := false }

theorem safe_crossing : crosses safeCall.model () use ∧ ¬ DirectUseOfUnsafeJNI safeCall.model () use :=
  ⟨⟨rfl,rfl,rfl⟩, by decide⟩

theorem declaration_only : ¬ crosses ({exposed with entered := false}).model () use := by
  rintro ⟨_,h,_⟩
  cases h

theorem no_impact : DirectUseOfUnsafeJNI exposed.model () use ∧
    ¬ observedImpact exposed.model () use (fun _ _ _ (_ : Unit) => False) () := by
  exact ⟨by decide, fun ⟨_,_,_,_,impossible⟩ => impossible⟩

def permittedSpec : CodeUseSpecification.Model Unit Unit Unit :=
  ⟨⟨(),[((),.permitted)]⟩,[use],⟨.framework,"Card","1"⟩,fun _ => True⟩

theorem without_695 : DirectUseOfUnsafeJNI exposed.model () use ∧
    ¬ UseOfLowLevelFunctionality permittedSpec (fun _ => True) := by
  refine ⟨by decide,?_⟩
  rintro ⟨u,mem,_,_,denied⟩
  simp only [permittedSpec, List.mem_singleton] at mem
  subst u
  cases denied

def checkedInput : InputValidation Unit := ⟨⟨fun _ => True,fun _ => True,fun _ => True,fun _ => some true⟩,fun _ => True⟩

theorem without_20 : DirectUseOfUnsafeJNI exposed.model () use ∧ ¬ ImproperInputValidation checkedInput () := by
  refine ⟨by decide, correctValidation_excludes_improperInputValidation ?_⟩
  exact ⟨true,rfl,by simp [Decision.Agrees,checkedInput]⟩

end CWE.JNI
