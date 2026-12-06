import Vulnology.CWE.ClassInformationObservation
import Vulnology.CWE.ClassInformationTransfers

namespace CWE.ClassInformation.Examples

def sample (instanceField stream : Bool) : Observation :=
  ⟨true,true,some false,[⟨⟨1,instanceField,stream,true,true,true⟩,true⟩]⟩

theorem present (k : Transfer) : (sample true true).finding k := by cases k <;> decide

theorem static_label (k : Transfer) : ¬ (sample false false).finding k := by cases k <;> decide

theorem transient_label : (sample true false).finding .serialization ∧ (sample true false).sensitiveStreamField = false :=
  ⟨by decide,rfl⟩

theorem unknown_refusal : ¬ ({sample true true with denial := none} : Observation).finding .serialization := by decide

theorem refused : ¬ ({sample true true with denial := some true} : Observation).finding .serialization := by decide

/-- The two occurrences are deliberately separate. The stream or copy must
make the same field obtainable under an independently denied decision. -/
def declaration : ClassInformation Bool Unit Unit where
  content := ⟨fun _ => True,fun _ _ => True,fun _ _ => True,fun _ => True⟩
  cloneable _ := True
  serializable _ := True
  explicitlyDeniesSerialization _ := some false

def observed (allowed : Bool) : ControlSphereExposure Bool Unit Unit Unit Transfer :=
  ⟨fun _ _ _ _ _ => True,fun _ _ _ _ _ => some allowed⟩

def publication (obtainable : Bool) : InformationExposure Bool Unit Unit Unit :=
  ⟨declaration.content,fun _ _ _ _ => obtainable = true,fun _ _ => some false⟩

def provision (_ : Bool) (_ : Unit) (_ : Transfer) (_ _ _ : Unit) : Prop := True
def transferPath (_ : Bool) (_ : Unit) (_ : Transfer) (_ : Bool) (_ _ : Unit) : Prop := True
def before (first second : Bool) : Prop := first = false ∧ second = true

theorem admitted (k : Transfer) : declaration.condition k false () := by
  refine ⟨?_,(),trivial,trivial,trivial,trivial⟩
  cases k
  · exact trivial
  · exact ⟨trivial,rfl⟩

theorem denied_provision (k : Transfer) :
    ExposureOfResourceToWrongSphere (declaration.exposure k () provision (observed false)) false :=
  to_exposure (admitted k) ⟨(),(),(),⟨trivial,trivial,trivial,trivial⟩,trivial,trivial,rfl⟩

theorem allowed_provision (k : Transfer) : declaration.condition k false () ∧
    ¬ ExposureOfResourceToWrongSphere (declaration.exposure k () provision (observed true)) false :=
  ⟨admitted k,approved_actual_provision_excludes_668 (fun _ _ _ _ _ => rfl)⟩

theorem later_obtainable (k : Transfer) : ExposureOfSensitiveInformation
    (declaration.laterExposure k false () before transferPath (publication true)) true :=
  can_precede (admitted k) (by decide) ⟨rfl,rfl⟩
    ⟨(),(),(),⟨trivial,trivial,trivial,trivial⟩,⟨trivial,trivial,trivial,trivial⟩,trivial,rfl,rfl⟩

theorem later_unobtainable (k : Transfer) : declaration.condition k false () ∧ ¬ ExposureOfSensitiveInformation
    (declaration.laterExposure k false () before transferPath (publication false)) true := by
  refine ⟨admitted k,?_⟩
  rintro ⟨_,_,_,_,⟨_,_,_,_,_,unavailable⟩,_⟩
  cases unavailable

end CWE.ClassInformation.Examples
