import Vulnology.CWE.InformationExposure
import Vulnology.CWE.ControlSphereModel
import Vulnology.CWE.InnerClass

namespace CWE.InnerClass

inductive SourceKind where | topLevel | inner | staticMember
  deriving DecidableEq

structure Observation where
  kind : SourceKind
  peer : Bool
  packageAccessible : Bool
  ownsItem : Bool
  sensitive : Bool
  intendedPrivate : Bool

def Observation.model (o : Observation) : Model Unit Unit Unit Unit where
  content := ⟨fun _ => True, fun _ _ => o.peer, fun _ _ => o.ownsItem, fun _ => o.sensitive⟩
  usedInner := fun _ _ => o.kind = .inner
  translatedPeer := fun _ _ _ => o.peer
  packageAccessible := fun _ _ => o.packageAccessible
  intendedPrivate := fun _ _ _ => o.intendedPrivate

abbrev Observation.finding (o : Observation) := UseOfInnerClassContainingSensitiveData o.model () ()

theorem Observation.finding_iff (o : Observation) :
    o.finding ↔ o.kind = .inner ∧ o.peer ∧ o.packageAccessible ∧ o.ownsItem ∧ o.sensitive ∧ o.intendedPrivate := by
  simp [Observation.finding, UseOfInnerClassContainingSensitiveData, Model.selected, Observation.model,
    InformationContent.SensitiveAt, and_assoc, and_left_comm, and_comm]

instance (o : Observation) : Decidable o.finding := decidable_of_iff _ o.finding_iff.symm

def privatePeer : Observation := ⟨.inner,true,true,true,true,true⟩

def closedPackage : ControlSphereExposure Unit Unit Unit Unit Unit :=
  ⟨fun _ _ _ _ _ => False, fun _ _ _ _ _ => some false⟩

theorem no_package_recipient :
    privatePeer.finding ∧ ¬ ExposureOfResourceToWrongSphere
      (privatePeer.model.exposure () closedPackage (fun _ _ _ _ _ _ => True)) () := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_,_,_,_,⟨provided,_⟩,_⟩
  exact provided

theorem nested_boundaries :
    ¬ ({ privatePeer with kind := .staticMember }).finding ∧ ¬ ({ privatePeer with ownsItem := false }).finding := by decide

end CWE.InnerClass
