import Vulnology.CWE.BeanSynchronizationParents

namespace CWE.BeanSynchronization.Examples

def shared : Observation Nat Unit Nat := ⟨⟨(),3,()⟩,.enterpriseBean,some .ordinaryBean,.core40,true,true,some (1,2)⟩
def singleton (text : Guideline) := {shared with concurrency := some .singletonBean, guideline := text}
def localOnly := {shared with participants := some (1,1)}
def container := {shared with concurrency := some .singletonContainer}
def regular := {shared with component := .application, concurrency := none}

theorem restricted : EJBUseOfSynchronizationPrimitives shared (shared.spec false) := by decide

theorem versioned_singleton :
    ¬ EJBUseOfSynchronizationPrimitives (singleton .core40) ((singleton .core40).spec false) ∧
    EJBUseOfSynchronizationPrimitives (singleton .catalogueQuotation) ((singleton .catalogueQuotation).spec false) :=
  ⟨by decide,by decide⟩

theorem container_managed : EJBUseOfSynchronizationPrimitives container (container.spec false) := by decide

theorem same_instance : ¬ EJBUseOfSynchronizationPrimitives localOnly (localOnly.spec false) := by decide
theorem outside_component : ¬ EJBUseOfSynchronizationPrimitives regular (regular.spec false) := by decide

theorem before_entry : EJBUseOfSynchronizationPrimitives shared (shared.spec false) ∧
    ¬ UseOfLowLevelFunctionality (shared.spec false) shared.coordinationAt := by
  refine ⟨restricted,?_⟩
  rintro ⟨_,present,_⟩
  simp [Observation.spec,EnterpriseBean.siteRestriction,EnterpriseBean.siteSpecification] at present

def coordinated : SynchronizationProtocol Unit Unit Unit Unit :=
  ⟨fun _ _ _ => False,fun _ => True,fun _ => True,fun _ => False,fun _ => True,
   fun _ _ _ _ => False,fun _ _ _ => True,fun _ _ _ => True,fun _ _ => True⟩

theorem correct_deployment : EJBUseOfSynchronizationPrimitives shared (shared.spec false) ∧
    ¬ IncorrectSynchronization (shared.protocol () (fun _ _ _ _ => True) coordinated) () :=
  ⟨restricted,allSchedulesCoordinated_excludes_incorrectSynchronization (fun _ _ _ _ _ _ _ => trivial)⟩

end CWE.BeanSynchronization.Examples
