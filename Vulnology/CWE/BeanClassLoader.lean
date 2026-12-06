import Vulnology.CWE.EnterpriseBeanRules

namespace CWE.BeanClassLoader

inductive Operation where
  | create | obtainCurrent | setContext | obtainOther | setOutputStream | inspectName
  deriving DecidableEq

def Operation.loaderUse : Operation → Bool
  | .create | .obtainCurrent | .setContext => true
  | .obtainOther | .setOutputStream | .inspectName => false

inductive Guideline where | catalogueQuotation | core40
  deriving DecidableEq

def Guideline.standard : Guideline → CallerSpecification.Standard
  | .catalogueQuotation => ⟨.framework, "Enterprise JavaBeans programming restrictions", "quoted in CWE 5.0, entry 578"⟩
  | .core40 => EnterpriseCalls.ejb40

def Guideline.prohibits (text : Guideline) : Operation → Bool
  | .create | .setContext | .setOutputStream => true
  | .obtainCurrent => decide (text = .catalogueQuotation)
  | .obtainOther | .inspectName => false

structure Observation (S T : Type) where
  use : ProhibitedCode.Use Unit S T
  component : EnterpriseCalls.Component
  guideline : Guideline
  applies : Bool
  operation : Operation

def Observation.loaderAt (e : Observation S T) (actual : ProhibitedCode.Use Unit S T) : Prop :=
  actual = e.use ∧ e.operation.loaderUse = true

def Observation.spec (e : Observation S T) (entered : Bool) :=
  EnterpriseBean.siteRestriction e.use e.guideline.standard (e.guideline.prohibits e.operation) e.applies entered

end CWE.BeanClassLoader

namespace CWE

def EJBUseOfClassLoader [DecidableEq T] (e : BeanClassLoader.Observation S T)
    (spec : CodeUseSpecification.Model Unit S T) : Prop :=
  EnterpriseBean.violates (fun _ => e.component ≠ .standalone) (fun _ => e.component = .enterpriseBean)
    (fun _ text => text = e.guideline.standard) e.loaderAt spec e.use

namespace BeanClassLoader

theorem Observation.violation_iff {S T : Type} [DecidableEq T] (e : Observation S T) (entered : Bool) :
    EJBUseOfClassLoader e (e.spec entered) ↔ e.component = .enterpriseBean ∧
      e.operation.loaderUse = true ∧ e.applies = true ∧ e.guideline.prohibits e.operation = true := by
  unfold EJBUseOfClassLoader EnterpriseBean.violates
  simp only [Observation.spec, EnterpriseBean.restriction_decision]
  cases h : e.component <;> simp [Observation.loaderAt, EnterpriseBean.siteRestriction,
    EnterpriseBean.siteSpecification, h]

instance [DecidableEq T] (e : Observation S T) (entered : Bool) : Decidable (EJBUseOfClassLoader e (e.spec entered)) :=
  decidable_of_iff _ (e.violation_iff entered).symm

theorem to_695 {S T : Type} [DecidableEq T] {e : Observation S T} {spec : CodeUseSpecification.Model Unit S T}
    (bad : EJBUseOfClassLoader e spec) (entered : e.use ∈ spec.uses) :
    UseOfLowLevelFunctionality spec e.loaderAt := EnterpriseBean.to_695 bad entered

def current (text : Guideline) : Observation Unit Unit := ⟨⟨(),(),()⟩,.enterpriseBean,text,true,.obtainCurrent⟩

theorem current_rules :
    EJBUseOfClassLoader (current .catalogueQuotation) ((current .catalogueQuotation).spec false) ∧
    ¬ EJBUseOfClassLoader (current .core40) ((current .core40).spec false) := by decide

theorem before_entry :
    let e := current .catalogueQuotation
    EJBUseOfClassLoader e (e.spec false) ∧ ¬ UseOfLowLevelFunctionality (e.spec false) e.loaderAt := by
  refine ⟨current_rules.1, ?_⟩
  rintro ⟨_, member, _⟩
  simp [Observation.spec, EnterpriseBean.siteRestriction, EnterpriseBean.siteSpecification] at member

end BeanClassLoader
end CWE
