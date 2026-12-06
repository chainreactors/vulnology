import Vulnology.CWE.EnterpriseCallObservation

namespace CWE.EnterpriseCalls

/-- All cases refer to one source use and an independently offered alternative. -/
def exampleCall (k : Facility) (component : Component := .application) : Observation Bool :=
  ⟨⟨(),7,false⟩,component,k,true,[true]⟩

theorem permitted_bypass (kind : Facility) :
    (exampleCall kind).model.bypass kind (exampleCall kind).use ∧
    ¬ UseOfLowLevelFunctionality ((exampleCall kind).spec .permitted true true)
        ((exampleCall kind).model.direct kind) := by
  let e := exampleCall kind
  refine ⟨(e.bypass_iff kind).mpr (by simp [e,exampleCall]), ?_⟩
  rintro ⟨use,member,_,_,prohibition⟩
  have eq : use = e.use := List.mem_singleton.mp member
  subst use
  rw [e.decision] at prohibition
  cases prohibition

def clientCall := exampleCall .socket .enterpriseBean

def serverCall : Observation Bool := { clientCall with provided := [] }

theorem bean_without_framework_alternative :
    EJBUseOfSockets serverCall.model (serverCall.spec .prohibited true false) serverCall.use ∧
    ¬ J2EEDirectUseOfSockets serverCall.model serverCall.use := by
  exact ⟨(serverCall.bean_iff ..).mpr (by decide),by rw [J2EEDirectUseOfSockets, serverCall.bypass_iff]; decide⟩

theorem direct_client_allowed :
    J2EEDirectUseOfSockets clientCall.model clientCall.use ∧
    ¬ EJBUseOfSockets clientCall.model (clientCall.spec .permitted true true) clientCall.use := by
  exact ⟨(clientCall.bypass_iff .socket).mpr (by decide),by rw [clientCall.bean_iff]; decide⟩

theorem bean_source_without_entry :
    EJBUseOfSockets serverCall.model (serverCall.spec .prohibited true false) serverCall.use ∧
    ¬ UseOfLowLevelFunctionality (serverCall.spec .prohibited true false) (serverCall.model.direct .socket) := by
  refine ⟨(serverCall.bean_iff ..).mpr (by decide), ?_⟩
  rintro ⟨_,member,_⟩
  cases member

/-- The extended description discusses risk in a product implementation of
a custom or standard protocol and the public availability of security guidance. -/
inductive Protocol where | custom | implementationOfStandard
  deriving DecidableEq

structure ProtocolReview where
  protocol : Protocol
  expertScrutiny : Bool
  /-- Each pair states who can use a given guidance item: implementer, adversary. -/
  guidance : List (Bool × Bool)
  confirmedIssues : List Nat

def ProtocolReview.needsScrutiny (p : ProtocolReview) := p.expertScrutiny = false
def ProtocolReview.sharedGuidance (p : ProtocolReview) :=
  p.protocol = .implementationOfStandard ∧ (true,true) ∈ p.guidance

theorem standard_risk_without_confirmed_issue :
    ∃ p : ProtocolReview, p.needsScrutiny ∧ p.sharedGuidance ∧ p.confirmedIssues = [] :=
  ⟨⟨.implementationOfStandard,false,[(true,true)],[]⟩,rfl,⟨rfl,by decide⟩,rfl⟩

theorem reviewed_custom_can_have_issue :
    ∃ p : ProtocolReview, p.protocol = .custom ∧ ¬ p.needsScrutiny ∧ 1 ∈ p.confirmedIssues :=
  ⟨⟨.custom,true,[],[1]⟩,rfl,by simp [ProtocolReview.needsScrutiny],by decide⟩

end CWE.EnterpriseCalls
