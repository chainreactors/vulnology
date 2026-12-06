import Vulnology.CWE.InformationExposure
import Vulnology.CWE.ControlSphereModel

namespace CWE.InnerClass

/-- The source class, the emitted peer and its sensitive item retain separate identities.
Containing data in a generated peer does not establish provision to a package actor. -/
structure Model (E C Artifact I : Type) where
  content : InformationContent E Artifact I
  usedInner : E → C → Prop
  translatedPeer : E → C → Artifact → Prop
  packageAccessible : E → Artifact → Prop
  intendedPrivate : E → C → I → Prop

def Model.selected (m : Model E C F I) (e : E) (c : C) (f : F) (i : I) : Prop :=
  m.usedInner e c ∧ m.translatedPeer e c f ∧ m.packageAccessible e f ∧
    m.content.SensitiveAt e f i ∧ m.intendedPrivate e c i

end CWE.InnerClass

namespace CWE

def UseOfInnerClassContainingSensitiveData (m : InnerClass.Model E C F I) (e : E) (c : C) : Prop :=
  ∃ f i, m.selected e c f i

namespace InnerClass

/-- Independent evidence identifies a capability provided to an actor through this specific peer and item. -/
def Model.exposure (m : Model E C F I) (c : C) (p : ControlSphereExposure E S A I B)
    (through : E → F → S → A → I → B → Prop) : ControlSphereExposure E S A I B where
  provided e s a i b := p.provided e s a i b ∧ ∃ f, m.selected e c f i ∧ through e f s a i b
  intended := p.intended

theorem to_668 {m : Model E C F I} {e c} {p : ControlSphereExposure E S A I B} {through}
    (bad : UseOfInnerClassContainingSensitiveData m e c)
    (delivered : ∀ f i, m.selected e c f i → ∃ s a b,
      through e f s a i b ∧ p.provided e s a i b ∧ p.intended e s a i b = some false) :
    ExposureOfResourceToWrongSphere (m.exposure c p through) e := by
  obtain ⟨f,i,selected⟩ := bad
  obtain ⟨s,a,b,path,provided,denied⟩ := delivered f i selected
  exact ⟨s,a,i,b,⟨provided,f,selected,path⟩,denied⟩

end InnerClass
end CWE
