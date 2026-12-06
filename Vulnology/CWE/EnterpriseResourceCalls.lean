import Vulnology.CWE.CWE1065ServerResourceManagement
import Vulnology.CWE.EnterpriseBeanRules

namespace CWE.EnterpriseCalls

inductive Facility where | connection | socket
  deriving DecidableEq

/-- Operation identifies the particular capability (for example, acquiring a
connection or accepting a peer). Different operations in one facility need
not have the same available APIs or the same governing specification. -/
structure Model (C S T V Op : Type) where
  resources : ServerResources C S T V Op
  facility : Op → Facility
  enterprise : C → Prop
  bean : C → Prop
  governsBean : C → CallerSpecification.Standard → Prop

variable {C S T V Op : Type}

def Model.direct (m : Model C S T V Op) (kind : Facility) (use : ProhibitedCode.Use C S T) : Prop :=
  ∃ op, (use,op) ∈ m.resources.lowLevelCalls ∧ m.facility op = kind

def Model.bypass (m : Model C S T V Op) (kind : Facility) (use : ProhibitedCode.Use C S T) : Prop :=
  m.enterprise use.scope ∧ ∃ op, (use,op) ∈ m.resources.lowLevelCalls ∧
    m.facility op = kind ∧ m.resources.bypassesAPI use op

end CWE.EnterpriseCalls

namespace CWE

variable {C S T V Op : Type}

def J2EEDirectManagementOfConnections (m : EnterpriseCalls.Model C S T V Op)
    (use : ProhibitedCode.Use C S T) := m.bypass .connection use

def J2EEDirectUseOfSockets (m : EnterpriseCalls.Model C S T V Op) (use : ProhibitedCode.Use C S T) :=
  m.bypass .socket use

def EJBUseOfSockets [DecidableEq C] [DecidableEq T] (m : EnterpriseCalls.Model C S T V Op)
    (spec : CodeUseSpecification.Model C S T) (use : ProhibitedCode.Use C S T) : Prop :=
  EnterpriseBean.violates m.enterprise m.bean m.governsBean (m.direct .socket) spec use

/-- Static source use and a runtime call entry are distinct evidence. The
parent's use inventory must identify the same component, site and target. -/
theorem EnterpriseCalls.Model.bypass_to_695 [DecidableEq C] [DecidableEq T] {m : EnterpriseCalls.Model C S T V Op}
    {kind : EnterpriseCalls.Facility} {spec : CodeUseSpecification.Model C S T} {use : ProhibitedCode.Use C S T}
    (wrong : m.bypass kind use) (entered : use ∈ spec.uses) (required : spec.required use)
    (prohibition : spec.policy.decision use = .ok .prohibited) : UseOfLowLevelFunctionality spec (m.direct kind) := by
  obtain ⟨_,op,found,role,_⟩ := wrong
  exact ⟨use,entered,required,⟨op,found,role⟩,prohibition⟩

theorem EnterpriseCalls.Model.bean_to_695 [DecidableEq C] [DecidableEq T] {m : EnterpriseCalls.Model C S T V Op}
    {spec : CodeUseSpecification.Model C S T} {use : ProhibitedCode.Use C S T}
    (wrong : EJBUseOfSockets m spec use) (entered : use ∈ spec.uses) :
    UseOfLowLevelFunctionality spec (m.direct .socket) :=
  EnterpriseBean.to_695 wrong entered

end CWE
