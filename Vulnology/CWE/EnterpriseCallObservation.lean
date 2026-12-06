import Vulnology.CWE.EnterpriseResourceCalls

namespace CWE.EnterpriseCalls

/-- The selected operation retains the source location and service identity.
The list contains all provided endpoints for exactly this operation and host. -/
structure Observation (Target : Type) where
  use : ProhibitedCode.Use Unit Nat Target
  component : Component
  facility : Facility
  lowLevel : Bool
  provided : List Target

def Observation.model (e : Observation T) : Model Unit Nat T Unit Facility where
  resources := {
    lowLevelCalls := if e.lowLevel then [(e.use,e.facility)] else []
    deployed := fun _ _ => e.component ≠ .standalone
    provides := fun _ _ op endpoint => op = e.facility ∧ endpoint ∈ e.provided }
  facility := id
  enterprise _ := e.component ≠ .standalone
  bean _ := e.component = .enterpriseBean
  governsBean _ standard := standard = ejb40

theorem Observation.bypass_iff (e : Observation T) (k : Facility) :
    e.model.bypass k e.use ↔ e.component ≠ .standalone ∧ e.lowLevel = true ∧ e.facility = k ∧
      e.provided ≠ [] ∧ e.use.target ∉ e.provided := by
  cases h : e.lowLevel <;> cases host : e.component <;> cases offers : e.provided <;>
    simp [Model.bypass, Observation.model, ServerResources.bypassesAPI,h,host,offers]

theorem Observation.direct_iff (e : Observation T) (k : Facility) :
    e.model.direct k e.use ↔ e.lowLevel = true ∧ e.facility = k := by
  cases h : e.lowLevel <;> simp [Model.direct, Observation.model,h]

instance [DecidableEq T] (e : Observation T) (k : Facility) : Decidable (e.model.bypass k e.use) :=
  decidable_of_iff _ (e.bypass_iff k).symm

/-- A reviewed socket rule applies to this exact site. The source checker
makes no runtime entry claim; concrete semantic cases can supply such evidence. -/
def Observation.spec (e : Observation T) (decision : ProhibitedCode.Decision) (applies entered : Bool) :
    CodeUseSpecification.Model Unit Nat T :=
  EnterpriseBean.siteSpecification e.use ejb40 decision applies entered

theorem Observation.decision [DecidableEq T] (e : Observation T) (d : ProhibitedCode.Decision) (a entered : Bool) :
    (e.spec d a entered).policy.decision e.use = .ok d :=
  EnterpriseBean.site_decision ..

theorem Observation.bean_iff [DecidableEq T] (e : Observation T) (d : ProhibitedCode.Decision) (a entered : Bool) :
    EJBUseOfSockets e.model (e.spec d a entered) e.use ↔
      e.component = .enterpriseBean ∧ e.lowLevel = true ∧ e.facility = .socket ∧
        a = true ∧ d = .prohibited := by
  rw [EJBUseOfSockets, EnterpriseBean.violates, e.direct_iff, e.decision]
  cases h : e.component <;> simp [Observation.model, Observation.spec,EnterpriseBean.siteSpecification,h,and_assoc]

instance [DecidableEq T] (e : Observation T) (d : ProhibitedCode.Decision) (a entered : Bool) :
    Decidable (EJBUseOfSockets e.model (e.spec d a entered) e.use) :=
  decidable_of_iff _ (e.bean_iff d a entered).symm

end CWE.EnterpriseCalls
