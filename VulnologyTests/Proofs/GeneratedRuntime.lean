import Vulnology.CWE.GeneratedRuntime

namespace VulnologyTests.Proofs.GeneratedRuntime

theorem case_1101_optional_component_path : (
open CWE in ∀ {A C E : Type} (m : GeneratedRuntime A C E) (a : A) (c : C) (e : E), m.inScope a c e → m.executes a c e false → ¬ RelianceOnRuntimeComponentInGeneratedCode m a c
) :=
by intro A C E m a c e scope ran; exact CWE.GeneratedRuntime.independent_execution scope ran

theorem case_1101_incidental_failure : (
open CWE in ∀ {A C E : Type} (m : GeneratedRuntime A C E) (a : A) (c : C), (∀ e, m.inScope a c e → ¬ m.executes a c e true) → ¬ RelianceOnRuntimeComponentInGeneratedCode m a c
) :=
by intro A C E m a c missing; exact CWE.GeneratedRuntime.unrelated_failure missing

end VulnologyTests.Proofs.GeneratedRuntime
