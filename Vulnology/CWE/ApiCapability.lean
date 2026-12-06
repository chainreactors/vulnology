import Vulnology.CWE.AuthorizationRules

namespace CWE.APICapability

structure Request (Run Interface Method Actor : Type) where
  run : Run
  api : Interface
  method : Method
  actor : Actor

structure Model (R I M A : Type) where
  listed : R → I → M → Prop
  outside : R → I → A → Prop
  dangerous : R → M → Prop
  access : AccessControl (Request R I M A)

end CWE.APICapability
namespace CWE

def ExposedDangerousMethodOrFunction {R I M A : Type} (m : APICapability.Model R I M A) (q : APICapability.Request R I M A) : Prop :=
  m.listed q.run q.api q.method ∧ m.outside q.run q.api q.actor ∧ m.dangerous q.run q.method ∧ UnauthorizedAccess m.access q

namespace APICapability

theorem same_access (bad : ExposedDangerousMethodOrFunction m q) : ImproperAccessControl m.access q :=
  unauthorizedAccess_implies_improperAccessControl bad.2.2.2

theorem to_284 {R I M A : Type} {m : Model R I M A} {q} {parent : AccessControl (Request R I M A)}
    (bad : ExposedDangerousMethodOrFunction m q) (scope : m.access.inScope q → parent.inScope q)
    (intent : parent.intended q → m.access.intended q) (effective : m.access.effective q → parent.effective q) :
    ImproperAccessControl parent q := by
  obtain ⟨_,_,_,inScope,denied,available⟩ := bad
  exact unauthorizedAccess_implies_improperAccessControl ⟨scope inScope, fun yes => denied (intent yes), effective available⟩

structure Observation where
  listed : Bool
  outside : Bool
  dangerous : Bool
  admitted : Bool
  permitted : Bool

def Observation.model (e : Observation) : Model Unit Unit Unit Unit :=
  ⟨fun _ _ _ => e.listed,fun _ _ _ => e.outside,fun _ _ => e.dangerous,
   ⟨fun _ => True,fun _ => e.permitted,fun _ => e.admitted,fun _ => e.admitted⟩⟩

def request : Request Unit Unit Unit Unit := ⟨(),(),(),()⟩

theorem Observation.decision (e : Observation) : ExposedDangerousMethodOrFunction e.model request ↔
    e.listed ∧ e.outside ∧ e.dangerous ∧ e.admitted ∧ e.permitted = false := by
  simp [ExposedDangerousMethodOrFunction,Observation.model,UnauthorizedAccess,and_comm,and_left_comm,and_assoc]

instance (e : Observation) : Decidable (ExposedDangerousMethodOrFunction e.model request) :=
  decidable_of_iff _ e.decision.symm

def exposed : Observation := ⟨true,true,true,true,false⟩

def approvedParent : AccessControl (Request Unit Unit Unit Unit) := ⟨fun _ => True,fun _ => True,fun _ => True,fun _ => True⟩

theorem other_parent : ExposedDangerousMethodOrFunction exposed.model request ∧
    ¬ ImproperAccessControl approvedParent request := by
  exact ⟨by decide,conformingControl_has_no_improperAccess (fun _ _ _ => trivial) (fun _ _ _ => trivial) _⟩

theorem uninvoked : ExposedDangerousMethodOrFunction exposed.model request ∧
    ¬ ExploitedAccessControl exposed.model.access (fun _ => False) request :=
  ⟨by decide,fun h => h.1⟩

end APICapability
end CWE
