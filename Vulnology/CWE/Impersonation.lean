import Vulnology.Mod.PrivilegeAssignment

namespace CWE.Impersonation

inductive Domain where | operatingSystem | fileSystem | application deriving DecidableEq, Repr
def Domain.hostResource : Domain → Bool
  | .operatingSystem | .fileSystem => true | .application => false

/-- The event fixes the application, request, machine and operation. The
process identity, a feasible impersonated token and the operation's approved
capabilities are separate observations. No credential material is required. -/
structure Context (Event Principal Capability : Type) where
  dotnet : Event → Prop
  aspnet : Event → Prop
  process : Event → Principal
  selected : Event → Principal → Prop
  fromConfiguration : Event → Principal → Prop
  effectiveSetting : Event → Option Bool
  has : Event → Principal → Capability → Prop
  needed : Event → Capability → Prop
  domain : Capability → Domain

variable {E P C : Type}

def Context.Excess (m : Context E P C) (e : E) (p : P) (cap : C) : Prop :=
  m.selected e p ∧ m.has e p cap ∧ ¬ m.needed e cap

def _root_.CWE.DotNetImpersonationEscalation (m : Context E P C) (e : E) (p : P) (cap : C) : Prop :=
  m.dotnet e ∧ m.Excess e p cap ∧ (m.domain cap).hostResource = true ∧ ¬ m.has e (m.process e) cap

def _root_.CWE.AspNetIdentityImpersonation (m : Context E P C) (e : E) (p : P) (cap : C) : Prop :=
  m.aspnet e ∧ m.effectiveSetting e = some true ∧ m.fromConfiguration e p ∧ m.Excess e p cap

theorem no_selected_identity {m : Context E P C} {e p cap} (absent : ¬ m.selected e p) :
    ¬ DotNetImpersonationEscalation m e p cap ∧ ¬ AspNetIdentityImpersonation m e p cap :=
  ⟨fun h => absent h.2.1.1,fun h => absent h.2.2.2.1⟩

theorem needed_capability {m : Context E P C} {e p cap} (necessary : m.needed e cap) :
    ¬ DotNetImpersonationEscalation m e p cap ∧ ¬ AspNetIdentityImpersonation m e p cap :=
  ⟨fun h => h.2.1.2.2 necessary,fun h => h.2.2.2.2.2 necessary⟩

theorem no_elevation {m : Context E P C} {e p cap} (already : m.has e (m.process e) cap) :
    ¬ DotNetImpersonationEscalation m e p cap := fun h => h.2.2.2 already

theorem disabled {m : Context E P C} {e p cap} (off : m.effectiveSetting e = some false) :
    ¬ AspNetIdentityImpersonation m e p cap := by
  intro bad
  have both := off.symm.trans bad.2.1
  cases both

theorem configured_to_host {m : Context E P C} {e p cap} (bad : AspNetIdentityImpersonation m e p cap)
    (net : m.dotnet e) (host : (m.domain cap).hostResource = true) (gained : ¬ m.has e (m.process e) cap) :
    DotNetImpersonationEscalation m e p cap := ⟨net,bad.2.2.2,host,gained⟩

theorem configured_without_elevation {m : Context E P C} {e p cap} (bad : AspNetIdentityImpersonation m e p cap)
    (already : m.has e (m.process e) cap) :
    AspNetIdentityImpersonation m e p cap ∧ ¬ DotNetImpersonationEscalation m e p cap := ⟨bad,no_elevation already⟩

/-- The parent is about assignment to this actor, not use of an identity that
already held a capability. Tie the capability and actor to the actual and
expected downstream spheres of a recorded assignment. -/
structure AssignmentEvidence (m : Context E P C) (e : E) (p : P) (cap : C) (Right : Type) where
  assignment : PrivilegeAssignment P Right C
  occurred : assignment.occurred p
  assigns : assignment.management.operation = .assign
  inScope : assignment.management.inScope p
  effective : m.selected e p → m.has e p cap → assignment.management.sphere assignment.management.actual p cap
  expected : assignment.management.sphere assignment.management.expected p cap → m.needed e cap

theorem excess_to_assignment {m : Context E P C} {e p cap} {Right : Type} (bad : m.Excess e p cap)
    (a : AssignmentEvidence m e p cap Right) : IncorrectPrivilegeAssignment a.assignment p :=
  ⟨a.occurred,a.assigns,a.inScope,cap,fun same => bad.2.2 (a.expected (same.mp (a.effective bad.1 bad.2.1)))⟩

theorem dotnet_to_266 {m : Context E P C} {e p cap} {Right : Type} (bad : DotNetImpersonationEscalation m e p cap)
    (a : AssignmentEvidence m e p cap Right) : IncorrectPrivilegeAssignment a.assignment p :=
  excess_to_assignment bad.2.1 a

theorem aspnet_to_266 {m : Context E P C} {e p cap} {Right : Type} (bad : AspNetIdentityImpersonation m e p cap)
    (a : AssignmentEvidence m e p cap Right) : IncorrectPrivilegeAssignment a.assignment p :=
  excess_to_assignment bad.2.2.2 a

theorem no_assignment {Right : Type} {a : PrivilegeAssignment P Right C} {p} (absent : ¬ a.occurred p) :
    ¬ IncorrectPrivilegeAssignment a p := fun h => absent h.1

inductive Identity where | process | request deriving DecidableEq

/-- A reviewed hypothetical context for one operation and capability. Values
are explicit so the same comparison can be replayed without impersonating any
principal or accessing host resources. -/
structure Scenario where
  setting : Bool
  selected : Bool
  configured : Bool
  tokenHas : Bool
  processHas : Bool
  necessary : Bool
  domain : Domain

def Scenario.model (s : Scenario) : Context Unit Identity Unit :=
  ⟨fun _ => True,fun _ => True,fun _ => .process,fun _ p => p = .request ∧ s.selected = true,
   fun _ p => p = .request ∧ s.configured = true,fun _ => some s.setting,
   fun _ p _ => (match p with | .request => s.tokenHas | .process => s.processHas) = true,
   fun _ _ => s.necessary = true,fun _ => s.domain⟩

theorem Scenario.host (s : Scenario) : DotNetImpersonationEscalation s.model () .request () ↔
    (s.selected = true ∧ s.tokenHas = true ∧ s.necessary = false) ∧ s.domain.hostResource = true ∧ s.processHas = false := by
  simp [DotNetImpersonationEscalation,Context.Excess,Scenario.model]

theorem Scenario.web (s : Scenario) : AspNetIdentityImpersonation s.model () .request () ↔
    s.setting = true ∧ s.configured = true ∧ s.selected = true ∧ s.tokenHas = true ∧ s.necessary = false := by
  simp [AspNetIdentityImpersonation,Context.Excess,Scenario.model]

end CWE.Impersonation
