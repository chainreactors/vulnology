import Vulnology.CWE.BeanDeviceGuidelines

namespace CWE.BeanDevice

def sample (api : API) (purpose : Purpose) (text : Guideline := .catalogueQuotation) : Observation Unit :=
  ⟨⟨(),2,()⟩,.enterpriseBean,text,true,⟨api,purpose⟩⟩

def display := sample .awtSwing .displayOutput
def keyboard := sample .awtSwing .keyboardInput
def file := sample .javaIO .file

theorem before_entry (e : Observation Unit) (k : Kind)
    (bad : e.model.violation k (e.spec false) e.use) :
    e.model.violation k (e.spec false) e.use ∧ ¬ UseOfLowLevelFunctionality (e.spec false) (e.model.attempted k) := by
  refine ⟨bad, ?_⟩
  rintro ⟨_,member,_⟩
  simp [Observation.spec, EnterpriseBean.siteRestriction, EnterpriseBean.siteSpecification] at member

theorem no_display_entry :
    EJBUseOfAWTSwing display.model (display.spec false) display.use ∧
    ¬ UseOfLowLevelFunctionality (display.spec false) (display.model.attempted .graphics) :=
  before_entry display .graphics (by decide)

theorem no_file_entry :
    EJBUseOfJavaIO file.model (file.spec false) file.use ∧
    ¬ UseOfLowLevelFunctionality (file.spec false) (file.model.attempted .fileSystem) :=
  before_entry file .fileSystem (by decide)

theorem changed_obligation :
    let modern := { file with guideline := .core40 }
    EJBUseOfJavaIO file.model (file.spec false) file.use ∧
      modern.guideline.force modern.operation = .caution ∧
      ¬ EJBUseOfJavaIO modern.model (modern.spec false) modern.use := by
  exact ⟨(file.violation_iff ..).mpr (by decide),rfl,by rw [EJBUseOfJavaIO, Observation.violation_iff]; decide⟩

/-- A local server display can be absent; the guideline prohibits even an attempt. -/
inductive DisplayResult where | noAttachedDisplay | displayed

def render (attached : Bool) := if attached then DisplayResult.displayed else .noAttachedDisplay

theorem attempt_with_no_display :
    EJBUseOfAWTSwing display.model (display.spec false) display.use ∧ render false = .noAttachedDisplay :=
  ⟨no_display_entry.1,rfl⟩

/-- A storage key can have different visible data at different bean instances.
The public source check establishes an attempted access, not its contents. -/
structure StorageObservation where
  firstInstance : Option Nat
  secondInstance : Option Nat

theorem local_file_divergence :
    ∃ hosts : StorageObservation, EJBUseOfJavaIO file.model (file.spec false) file.use ∧
      hosts.firstInstance.isSome ∧ hosts.secondInstance.isSome ∧ hosts.firstInstance ≠ hosts.secondInstance :=
  ⟨⟨some 1,some 2⟩,no_file_entry.1,rfl,rfl,by decide⟩

end CWE.BeanDevice
