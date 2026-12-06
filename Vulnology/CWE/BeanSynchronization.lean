import Vulnology.Theories.Material
import Vulnology.CWE.EnterpriseBeanRules

namespace CWE.BeanSynchronization

inductive Concurrency where | ordinaryBean | singletonContainer | singletonBean
  deriving DecidableEq, Lean.FromJson

inductive Guideline where | catalogueQuotation | core40 deriving DecidableEq

def Guideline.standard : Guideline → CallerSpecification.Standard
  | .catalogueQuotation => ⟨.framework,"Enterprise JavaBeans programming restrictions","quoted in CWE 5.0, entry 574"⟩
  | .core40 => EnterpriseCalls.ejb40

def Guideline.restricts (g : Guideline) (deployment : Option Concurrency) : Bool :=
  match deployment with
  | none => false
  | some .singletonBean => decide (g = .catalogueQuotation)
  | some .ordinaryBean | some .singletonContainer => true

structure Observation (Site Target Instance : Type) where
  use : ProhibitedCode.Use Unit Site Target
  component : EnterpriseCalls.Component
  concurrency : Option Concurrency
  guideline : Guideline
  applies : Bool
  primitive : Bool
  participants : Option (Instance × Instance)

/-- The identities describe the intended execution group, independently of
whether this monitor could enforce coordination in this deployment. -/
def Observation.betweenInstances [DecidableEq I] (e : Observation S T I) : Bool :=
  e.primitive && e.participants.any (fun (a,b) => decide (a ≠ b))

def Observation.coordinationAt [DecidableEq I] (e : Observation S T I) (u : ProhibitedCode.Use Unit S T) : Prop :=
  u = e.use ∧ e.betweenInstances = true

def Observation.spec (e : Observation S T I) (entered : Bool) :=
  EnterpriseBean.siteRestriction e.use e.guideline.standard (e.guideline.restricts e.concurrency) e.applies entered

end CWE.BeanSynchronization

namespace CWE

def EJBUseOfSynchronizationPrimitives [DecidableEq I] [DecidableEq T] (e : BeanSynchronization.Observation S T I)
    (spec : CodeUseSpecification.Model Unit S T) : Prop :=
  EnterpriseBean.violates (fun _ => e.component ≠ .standalone) (fun _ => e.component = .enterpriseBean)
    (fun _ text => text = e.guideline.standard) e.coordinationAt spec e.use

namespace BeanSynchronization

theorem Observation.correct [DecidableEq I] [DecidableEq T] (e : Observation S T I) (entered : Bool) :
    EJBUseOfSynchronizationPrimitives e (e.spec entered) ↔ e.component = .enterpriseBean ∧
      e.betweenInstances = true ∧ e.applies = true ∧ e.guideline.restricts e.concurrency = true := by
  unfold EJBUseOfSynchronizationPrimitives EnterpriseBean.violates
  simp only [Observation.spec,EnterpriseBean.restriction_decision]
  cases h : e.component <;> simp [Observation.coordinationAt,EnterpriseBean.siteRestriction,
    EnterpriseBean.siteSpecification,h]

instance [DecidableEq I] [DecidableEq T] (e : Observation S T I) (entered : Bool) :
    Decidable (EJBUseOfSynchronizationPrimitives e (e.spec entered)) :=
  decidable_of_iff _ (e.correct entered).symm

/-- A JVM-local monitor identity includes its JVM. A common source-level
monitor name does not create a shared object between two different JVMs. -/
theorem separate_jvms {JVM Key : Type} {first second : JVM} (sameKey : Key) (separate : first ≠ second) :
    (first,sameKey) ≠ (second,sameKey) := fun equal => separate (congrArg Prod.fst equal)

end BeanSynchronization
end CWE
