import Vulnology.CWE.RemoteCallTimeout

namespace VulnologyTests.Proofs.RemoteCallTimeout

theorem case_1088_finite_effective_timeout : (
open CWE in ∀ {I R : Type} {m : RemoteAccess I R} {i : I}, (∀ r limit, m.calls i r → m.synchronous i → m.remote i r → m.effective i r limit → ∃ budget, limit = .finite budget) → ¬ SynchronousAccessWithoutTimeout m i
) :=
@CWE.RemoteAccess.bounded

theorem case_1088_same_call_and_target : (
open CWE in ∀ (sync remote : Prop) (limit : CallTimeout), SynchronousAccessWithoutTimeout (RemoteAccess.observed sync remote limit) () ↔ sync ∧ remote ∧ limit.unbounded
) :=
CWE.RemoteAccess.observed_iff

theorem case_1088_asynchronous_or_local : (
open CWE in ∀ limit, (¬ SynchronousAccessWithoutTimeout (RemoteAccess.observed False True limit) ()) ∧ (¬ SynchronousAccessWithoutTimeout (RemoteAccess.observed True False limit) ())
) :=
by intro limit; simp [CWE.RemoteAccess.observed_iff]

end VulnologyTests.Proofs.RemoteCallTimeout
