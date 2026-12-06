import Vulnology.Theories.Material
import Vulnology.CWE.BeanDeviceOperations

namespace CWE.BeanDevice

/-- The historical prohibitory wording is pinned by the catalogue quotation;
no historical release number is inferred from that text. -/
inductive Guideline where | catalogueQuotation | core40
  deriving DecidableEq, Lean.FromJson

def Guideline.standard : Guideline → CallerSpecification.Standard
  | .catalogueQuotation => ⟨.framework,"Enterprise JavaBeans programming restrictions","quoted in CWE 5.0, entries 575/576"⟩
  | .core40 => EnterpriseCalls.ejb40

inductive Force where | prohibited | caution | outside
  deriving DecidableEq

def Guideline.force (text : Guideline) (op : Operation) : Force :=
  if op.matches .graphics then .prohibited
  else if op.matches .fileSystem then
    match text with | .catalogueQuotation => .prohibited | .core40 => .caution
  else .outside

structure Observation (T : Type) where
  use : ProhibitedCode.Use Unit Nat T
  component : EnterpriseCalls.Component
  guideline : Guideline
  applies : Bool
  operation : Operation

def Observation.model (e : Observation T) : Model Unit Nat T where
  component _ := e.component
  governs _ standard := standard = e.guideline.standard
  attempts actual op := actual.site = e.use.site ∧ actual.target = e.use.target ∧ op = e.operation

/-- Advisory language and out-of-scope operations supply no prohibition.
Neither judgment is converted into an explicit permission. -/
def Observation.spec (e : Observation T) (entered : Bool) : CodeUseSpecification.Model Unit Nat T :=
  EnterpriseBean.siteRestriction e.use e.guideline.standard
    (decide (e.guideline.force e.operation = .prohibited)) e.applies entered

theorem Observation.decision_iff [DecidableEq T] (e : Observation T) (entered : Bool) :
    (e.spec entered).policy.decision e.use = .ok .prohibited ↔ e.guideline.force e.operation = .prohibited := by
  simp only [Observation.spec, EnterpriseBean.restriction_decision, decide_eq_true_eq]

theorem Observation.violation_iff [DecidableEq T] (e : Observation T) (k : Kind) (entered : Bool) :
    e.model.violation k (e.spec entered) e.use ↔ e.component = .enterpriseBean ∧ e.operation.matches k = true ∧
      e.applies = true ∧ e.guideline.force e.operation = .prohibited := by
  unfold Model.violation EnterpriseBean.violates
  rw [e.decision_iff]
  cases c : e.component <;>
    simp [Observation.model, Model.attempted, Observation.spec, EnterpriseBean.siteRestriction, EnterpriseBean.siteSpecification,c,and_assoc]

instance [DecidableEq T] (e : Observation T) (k : Kind) (entered : Bool) :
    Decidable (e.model.violation k (e.spec entered) e.use) := decidable_of_iff _ (e.violation_iff k entered).symm

end CWE.BeanDevice
