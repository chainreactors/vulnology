import Vulnology.CWE.Impersonation

namespace VulnologyTests.Proofs.Impersonation

theorem case_520_context : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, DotNetImpersonationEscalation m e p cap ↔ m.dotnet e ∧ m.Excess e p cap ∧ (m.domain cap).hostResource = true ∧ ¬ m.has e (m.process e) cap
) :=
Iff.rfl

theorem case_520_feasible : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, m.Excess e p cap ↔ m.selected e p ∧ m.has e p cap ∧ ¬ m.needed e cap
) :=
Iff.rfl

theorem case_520_no_elevation : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, m.has e (m.process e) cap → ¬ DotNetImpersonationEscalation m e p cap
) :=
CWE.Impersonation.no_elevation

theorem case_520_unselected : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, ¬ m.selected e p → ¬ DotNetImpersonationEscalation m e p cap
) :=
fun h => (CWE.Impersonation.no_selected_identity h).1

theorem case_520_needed : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, m.needed e cap → ¬ DotNetImpersonationEscalation m e p cap
) :=
fun h => (CWE.Impersonation.needed_capability h).1

theorem case_556_context : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, AspNetIdentityImpersonation m e p cap ↔ m.aspnet e ∧ m.effectiveSetting e = some true ∧ m.fromConfiguration e p ∧ m.Excess e p cap
) :=
Iff.rfl

theorem case_556_disabled : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, m.effectiveSetting e = some false → ¬ AspNetIdentityImpersonation m e p cap
) :=
CWE.Impersonation.disabled

theorem case_556_unselected : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, ¬ m.selected e p → ¬ AspNetIdentityImpersonation m e p cap
) :=
fun h => (CWE.Impersonation.no_selected_identity h).2

theorem case_556_needed : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, m.needed e cap → ¬ AspNetIdentityImpersonation m e p cap
) :=
fun h => (CWE.Impersonation.needed_capability h).2

theorem case_556_host_overlap : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, AspNetIdentityImpersonation m e p cap → m.dotnet e → (m.domain cap).hostResource = true → ¬ m.has e (m.process e) cap → DotNetImpersonationEscalation m e p cap
) :=
CWE.Impersonation.configured_to_host

theorem case_556_existing_process : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, AspNetIdentityImpersonation m e p cap → m.has e (m.process e) cap → AspNetIdentityImpersonation m e p cap ∧ ¬ DotNetImpersonationEscalation m e p cap
) :=
CWE.Impersonation.configured_without_elevation

theorem case_520_observed : (
open CWE CWE.Impersonation in ∀ s : Scenario, DotNetImpersonationEscalation s.model () .request () ↔ (s.selected = true ∧ s.tokenHas = true ∧ s.necessary = false) ∧ s.domain.hostResource = true ∧ s.processHas = false
) :=
CWE.Impersonation.Scenario.host

theorem case_556_observed : (
open CWE CWE.Impersonation in ∀ s : Scenario, AspNetIdentityImpersonation s.model () .request () ↔ s.setting = true ∧ s.configured = true ∧ s.selected = true ∧ s.tokenHas = true ∧ s.necessary = false
) :=
CWE.Impersonation.Scenario.web

theorem case_520_concrete_excess : (
open CWE CWE.Impersonation in DotNetImpersonationEscalation (⟨true,true,true,true,false,false,.fileSystem⟩ : Scenario).model () .request ()
) :=
(CWE.Impersonation.Scenario.host ⟨true,true,true,true,false,false,.fileSystem⟩).mpr (by decide)

theorem case_520_concrete_excluded : (
open CWE CWE.Impersonation in ¬ DotNetImpersonationEscalation (⟨true,true,true,true,true,false,.fileSystem⟩ : Scenario).model () .request ()
) :=
(not_congr (CWE.Impersonation.Scenario.host ⟨true,true,true,true,true,false,.fileSystem⟩)).mpr (by decide)

theorem case_556_concrete_excess : (
open CWE CWE.Impersonation in AspNetIdentityImpersonation (⟨true,true,true,true,true,false,.application⟩ : Scenario).model () .request ()
) :=
(CWE.Impersonation.Scenario.web ⟨true,true,true,true,true,false,.application⟩).mpr (by decide)

theorem case_556_concrete_excluded : (
open CWE CWE.Impersonation in ¬ AspNetIdentityImpersonation (⟨true,true,false,true,false,false,.fileSystem⟩ : Scenario).model () .request ()
) :=
(not_congr (CWE.Impersonation.Scenario.web ⟨true,true,false,true,false,false,.fileSystem⟩)).mpr (by decide)

theorem case_520_to_266 : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, ∀ {Right : Type}, DotNetImpersonationEscalation m e p cap → ∀ a : AssignmentEvidence m e p cap Right, IncorrectPrivilegeAssignment a.assignment p
) :=
CWE.Impersonation.dotnet_to_266

theorem case_520_without_266 : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, ∀ {Right : Type} (a : PrivilegeAssignment P Right C), DotNetImpersonationEscalation m e p cap → ¬ a.occurred p → DotNetImpersonationEscalation m e p cap ∧ ¬ IncorrectPrivilegeAssignment a p
) :=
fun _ h absent => ⟨h,CWE.Impersonation.no_assignment absent⟩

theorem case_556_to_266 : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, ∀ {Right : Type}, AspNetIdentityImpersonation m e p cap → ∀ a : AssignmentEvidence m e p cap Right, IncorrectPrivilegeAssignment a.assignment p
) :=
CWE.Impersonation.aspnet_to_266

theorem case_556_without_266 : (
open CWE CWE.Impersonation in ∀ {E P C : Type} {m : CWE.Impersonation.Context E P C} {e p cap}, ∀ {Right : Type} (a : PrivilegeAssignment P Right C), AspNetIdentityImpersonation m e p cap → ¬ a.occurred p → AspNetIdentityImpersonation m e p cap ∧ ¬ IncorrectPrivilegeAssignment a p
) :=
fun _ h absent => ⟨h,CWE.Impersonation.no_assignment absent⟩

end VulnologyTests.Proofs.Impersonation
