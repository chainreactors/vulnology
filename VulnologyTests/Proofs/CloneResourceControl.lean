import Vulnology.CWE.CloneResourceControl

namespace VulnologyTests.Proofs.CloneResourceControl

theorem case_580_uncontrolled_return : (
open CWE in ∀ {S State Event Resource : Type} (m : CloneBody S) (p : ResourceProtocol State Event Resource) (initial : State), (∀ r ∈ m.returns, r.producer ∉ r.superCloneResults → ∃ (events : List Event) (final : State) (resource : Resource), TransitionSystem.Runs p.step initial events final ∧ p.inScope final resource ∧ ¬ p.controlled final resource) → CloneMethodWithoutSuperClone m → ImproperResourceControl p initial
) :=
@CWE.CloneBody.uncontrolled_return

theorem case_580_controlled_copy : (
open CWE in ∃ (m : CloneBody Nat) (p : ResourceProtocol Unit Unit Unit), CloneMethodWithoutSuperClone m ∧ ¬ ImproperResourceControl p ()
) :=
CWE.CloneBody.controlled_copy

end VulnologyTests.Proofs.CloneResourceControl
