import Vulnology.CWE.MutableHandoffExposure

namespace VulnologyTests.Proofs.MutableHandoffExposure

theorem case_374_denied_write_parent : (
open CWE CWE.MutableHandoff in ∀ {E S A O : Type} {p : WritePolicy E S A O} {obs : E → Delivery A O} {e u}, PassingMutableObjectsToUntrustedMethod (obs e) u → (∀ a, (obs e).recipient = some a → u a → ∀ o, (obs e).Shared o → ∃ s, p.member e s a ∧ p.intended e s a o = some false) → ExposureOfResourceToWrongSphere (p.exposure obs) e
) :=
by intro E S A O p obs e u violation denied; exact CWE.MutableHandoff.denied_handoff_exposes violation denied

theorem case_374_approved_write_parent_boundary : (
open CWE CWE.MutableHandoff in ∀ {E S A O : Type} (p : WritePolicy E S A O) (obs : E → Delivery A O) (e u), PassingMutableObjectsToUntrustedMethod (obs e) u → (∀ s a o, p.intended e s a o = some true) → ¬ ExposureOfResourceToWrongSphere (p.exposure obs) e
) :=
by intro E S A O p obs e u _ approved; apply CWE.approved_actual_provision_excludes_668; intro s a o _ _; exact approved s a o

theorem case_375_denied_write_parent : (
open CWE CWE.MutableHandoff in ∀ {E S A O : Type} {p : WritePolicy E S A O} {obs : E → Delivery A O} {e u}, ReturningMutableObjectToUntrustedCaller (obs e) u → (∀ a, (obs e).recipient = some a → u a → ∀ o, (obs e).Shared o → ∃ s, p.member e s a ∧ p.intended e s a o = some false) → ExposureOfResourceToWrongSphere (p.exposure obs) e
) :=
by intro E S A O p obs e u violation denied; exact CWE.MutableHandoff.denied_handoff_exposes violation denied

theorem case_375_approved_write_parent_boundary : (
open CWE CWE.MutableHandoff in ∀ {E S A O : Type} (p : WritePolicy E S A O) (obs : E → Delivery A O) (e u), ReturningMutableObjectToUntrustedCaller (obs e) u → (∀ s a o, p.intended e s a o = some true) → ¬ ExposureOfResourceToWrongSphere (p.exposure obs) e
) :=
by intro E S A O p obs e u _ approved; apply CWE.approved_actual_provision_excludes_668; intro s a o _ _; exact approved s a o

theorem case_374_individual_object_denial : (
open CWE CWE.MutableHandoff in ∀ {E S A O : Type} {p : WritePolicy E S A O} {obs : E → Delivery A O} {e u o}, PassingMutableObjectsToUntrustedMethod (obs e) u → (obs e).Shared o → (∀ a, (obs e).recipient = some a → u a → ∃ s, p.member e s a ∧ p.intended e s a o = some false) → ExposureOfResourceToWrongSphere (p.exposure obs) e
) :=
by intro E S A O p obs e u o wrong shared denied; exact CWE.MutableHandoff.denied_shared_object_exposes wrong shared denied

theorem case_375_individual_object_denial : (
open CWE CWE.MutableHandoff in ∀ {E S A O : Type} {p : WritePolicy E S A O} {obs : E → Delivery A O} {e u o}, ReturningMutableObjectToUntrustedCaller (obs e) u → (obs e).Shared o → (∀ a, (obs e).recipient = some a → u a → ∃ s, p.member e s a ∧ p.intended e s a o = some false) → ExposureOfResourceToWrongSphere (p.exposure obs) e
) :=
by intro E S A O p obs e u o wrong shared denied; exact CWE.MutableHandoff.denied_shared_object_exposes wrong shared denied

end VulnologyTests.Proofs.MutableHandoffExposure
