import Vulnology.CWE.ClassInformation
import Vulnology.CWE.ControlSphereModel

namespace CWE.ClassInformation

variable {E C I S A Output : Type}

/-- Link a sensitive item of this class to a capability actually provided
through the selected transfer. The actor decision is independently supplied. -/
def exposure (m : ClassInformation E C I) (k : Transfer) (c : C)
    (through : E → C → Transfer → S → A → I → Prop) (p : ControlSphereExposure E S A I Transfer) :
    ControlSphereExposure E S A I Transfer where
  provided e s a i act := act = k ∧ m.admits k c ∧ m.content.SensitiveAt e c i ∧
    through e c k s a i ∧ p.provided e s a i act
  intended := p.intended

theorem to_exposure {m : ClassInformation E C I} {k e c} {p : ControlSphereExposure E S A I Transfer}
    {through : E → C → Transfer → S → A → I → Prop} (bad : m.condition k e c)
    (denied : ∃ i s a, m.content.SensitiveAt e c i ∧ through e c k s a i ∧
      p.provided e s a i k ∧ p.intended e s a i k = some false) :
    ExposureOfResourceToWrongSphere (m.exposure k c through p) e := by
  obtain ⟨i,s,a,item,path,provided,intent⟩ := denied
  exact actual_unintended_provision_is_668 (sphere := s) (actor := a) (resource := i) (behavior := k)
    ⟨rfl,bad.1,item,path,provided⟩ intent

/-- CanPrecede is conditional. A later artifact must contain the same item and
a denied actor must actually be able to obtain it through this transfer. -/
def laterExposure (m : ClassInformation E C I) (k : Transfer) (source : E) (c : C) (precedes : E → E → Prop)
    (path : E → C → Transfer → E → Output → I → Prop) (p : InformationExposure E Output I A) :
    InformationExposure E Output I A where
  content := p.content
  obtainable later output a i := source ≠ later ∧ precedes source later ∧ m.admits k c ∧ m.content.SensitiveAt source c i ∧
    path source c k later output i ∧ p.obtainable later output a i
  authorization := p.authorization

theorem can_precede {m : ClassInformation E C I} {k source c later} {precedes : E → E → Prop}
    {path : E → C → Transfer → E → Output → I → Prop} {p : InformationExposure E Output I A}
    (bad : m.condition k source c) (distinct : source ≠ later) (ordered : precedes source later)
    (subsequent : ∃ i out a, m.content.SensitiveAt source c i ∧
      p.content.SensitiveAt later out i ∧ path source c k later out i ∧ p.obtainable later out a i ∧
      p.authorization a i = some false) : ExposureOfSensitiveInformation (m.laterExposure k source c precedes path p) later := by
  obtain ⟨i,out,a,item,content,route,obtained,denied⟩ := subsequent
  exact ⟨out,i,a,content,⟨distinct,ordered,bad.1,item,route,obtained⟩,denied⟩

end CWE.ClassInformation
