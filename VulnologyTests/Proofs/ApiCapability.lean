import Vulnology.CWE.ApiCapability

namespace VulnologyTests.Proofs.ApiCapability

theorem case_749_decision : (
open CWE CWE.APICapability in ∀ e : Observation, ExposedDangerousMethodOrFunction e.model request ↔ e.listed ∧ e.outside ∧ e.dangerous ∧ e.admitted ∧ e.permitted = false
) :=
CWE.APICapability.Observation.decision

theorem case_749_exposed : (
open CWE CWE.APICapability in ExposedDangerousMethodOrFunction exposed.model request
) :=
by decide

theorem case_749_unlisted : (
open CWE CWE.APICapability in ¬ ExposedDangerousMethodOrFunction ({exposed with listed := false}).model request
) :=
by decide

theorem case_749_within_boundary : (
open CWE CWE.APICapability in ¬ ExposedDangerousMethodOrFunction ({exposed with outside := false}).model request
) :=
by decide

theorem case_749_ordinary_capability : (
open CWE CWE.APICapability in ¬ ExposedDangerousMethodOrFunction ({exposed with dangerous := false}).model request
) :=
by decide

theorem case_749_restricted : (
open CWE CWE.APICapability in ¬ ExposedDangerousMethodOrFunction ({exposed with admitted := false}).model request
) :=
by decide

theorem case_749_authorized : (
open CWE CWE.APICapability in ¬ ExposedDangerousMethodOrFunction ({exposed with permitted := true}).model request
) :=
by decide

theorem case_749_uninvoked : (
open CWE CWE.APICapability in ExposedDangerousMethodOrFunction exposed.model request ∧ ¬ ExploitedAccessControl exposed.model.access (fun _ => False) request
) :=
CWE.APICapability.uninvoked

theorem case_749_to_284 : (
open CWE CWE.APICapability in ∀ {R I M A : Type} {m : Model R I M A} {q} {parent : AccessControl (Request R I M A)}, ExposedDangerousMethodOrFunction m q → (m.access.inScope q → parent.inScope q) → (parent.intended q → m.access.intended q) → (m.access.effective q → parent.effective q) → ImproperAccessControl parent q
) :=
by intros R I M A m q parent bad scope intent effective; exact CWE.APICapability.to_284 bad scope intent effective

theorem case_749_without_284 : (
open CWE CWE.APICapability in ExposedDangerousMethodOrFunction exposed.model request ∧ ¬ ImproperAccessControl approvedParent request
) :=
CWE.APICapability.other_parent

end VulnologyTests.Proofs.ApiCapability
