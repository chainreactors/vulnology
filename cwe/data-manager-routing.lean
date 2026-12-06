namespace CWE.DataManagerRouting

/-- Governed access sites and the component paths they actually use in the
selected architecture. A component can mediate an access anywhere on its path. -/
structure Routes (Site Component : Type) where
  expected : Component
  accesses : List (Site × List Component)

structure Deployment (Component : Type) where
  dedicatedCentral : Component → Prop
  uses : Component → Prop

end CWE.DataManagerRouting

namespace CWE

open DataManagerRouting

def DataAccessOutsideExpectedManager {Site Component : Type} (r : Routes Site Component) : Prop :=
  ∃ access ∈ r.accesses, r.expected ∉ access.2

instance {Site Component : Type} [DecidableEq Component] (r : Routes Site Component) :
    Decidable (DataAccessOutsideExpectedManager r) := by
  unfold DataAccessOutsideExpectedManager
  infer_instance

def DataAccessOutsideDedicatedCentralManager {Site Component : Type}
    (r : Routes Site Component) (d : Deployment Component) : Prop :=
  d.dedicatedCentral r.expected ∧ d.uses r.expected ∧ DataAccessOutsideExpectedManager r

theorem dedicatedCentralAccess_implies_expectedManager {Site Component : Type}
    {r : Routes Site Component} {d : Deployment Component}
    (violation : DataAccessOutsideDedicatedCentralManager r d) : DataAccessOutsideExpectedManager r :=
  violation.2.2

theorem allAccessesMediated_iff {Site Component : Type} {r : Routes Site Component} [DecidableEq Component] :
    ¬ DataAccessOutsideExpectedManager r ↔ ∀ access ∈ r.accesses, r.expected ∈ access.2 := by
  simp [DataAccessOutsideExpectedManager]

end CWE

namespace CWE.DataManagerRouting

inductive Rule where
  | expectedManager | dedicatedCentral
  deriving DecidableEq

def Rule.meaning {Site Component : Type} (rule : Rule) (r : Routes Site Component)
    (d : Deployment Component) : Prop :=
  match rule with
  | .expectedManager => DataAccessOutsideExpectedManager r
  | .dedicatedCentral => DataAccessOutsideDedicatedCentralManager r d

inductive Error where
  | missingDesignation | expectedUseUnobserved
  deriving DecidableEq

/-- A receipt gives affirmative evidence of use. Absence of a receipt for a
component leaves its actual deployment open. The designation concerns the
expected component in the routing contract. -/
structure Evidence (Site Component : Type) where
  routes : Routes Site Component
  dedicated : Option Bool
  used : List Component

def Evidence.Compatible {Site Component : Type} (e : Evidence Site Component) (d : Deployment Component) : Prop :=
  (∀ b ∈ e.dedicated, d.dedicatedCentral e.routes.expected ↔ b = true) ∧
    ∀ c ∈ e.used, d.uses c

def Evidence.assess {Site Component : Type} [DecidableEq Component] (e : Evidence Site Component) (rule : Rule) :
    Except Error Bool :=
  if DataAccessOutsideExpectedManager e.routes then
    match rule with
    | .expectedManager => .ok true
    | .dedicatedCentral =>
      match e.dedicated with
      | none => .error .missingDesignation
      | some false => .ok false
      | some true => if e.routes.expected ∈ e.used then .ok true else .error .expectedUseUnobserved
  else .ok false

/-- Either successful decision holds in every deployment consistent with the
observations. Unknown use is sufficient to exclude a finding only when a
different necessary premise has already been refuted. -/
theorem Evidence.assessed_iff {Site Component : Type} [DecidableEq Component]
    {e : Evidence Site Component} {rule : Rule} {b : Bool} (d : Deployment Component)
    (consistent : e.Compatible d) (actual : e.assess rule = .ok b) :
    b = true ↔ rule.meaning e.routes d := by
  by_cases bypass : DataAccessOutsideExpectedManager e.routes
  · cases rule with
    | expectedManager =>
      simpa [Rule.meaning, bypass, Evidence.assess] using actual.symm
    | dedicatedCentral =>
      cases role : e.dedicated with
      | none => simp [Evidence.assess, bypass, role] at actual
      | some value =>
        have designation := consistent.1 value (by simp [role])
        cases value with
        | false =>
          simp [Evidence.assess, bypass, role] at actual
          subst b
          simp [Rule.meaning, DataAccessOutsideDedicatedCentralManager, designation]
        | true =>
          by_cases used : e.routes.expected ∈ e.used
          · simp [Evidence.assess, bypass, role, used] at actual
            subst b
            simp [Rule.meaning, DataAccessOutsideDedicatedCentralManager,
              designation, consistent.2 _ used, bypass]
          · simp [Evidence.assess, bypass, role, used] at actual
  · have result : false = b := by simpa [Evidence.assess, bypass] using actual
    cases rule <;> simp [← result, Rule.meaning, DataAccessOutsideDedicatedCentralManager, bypass]

end CWE.DataManagerRouting
