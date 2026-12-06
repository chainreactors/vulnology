import Vulnology.CWE.PackageScopeControl

namespace VulnologyTests.Proofs.PackageScopeControl

theorem case_487_reachable_resource_loss : (
open CWE CWE.PackageBoundary in ∀ {S E R P G A : Type} (m : PackageBoundary R P G) (x : Execution S E R P G A) {initial final : S} {history : List E} {r p g a}, RelianceOnPackageLevelScope m r p g → TransitionSystem.Runs x.step initial history final → x.inScope final r → x.admitted final r p a → ¬ x.authorized r g a → ImproperResourceControl (x.protocol m) initial
) :=
by intro S E R P G A m x initial final history r p g a weak run scope access outside; exact CWE.PackageBoundary.reachable_loss m x weak run scope access outside

theorem case_487_reliance_without_resource_loss : (
open CWE CWE.PackageBoundary in ∃ (m : PackageBoundary Unit Unit Unit) (x : Execution Unit Unit Unit Unit Unit Unit), RelianceOnPackageLevelScope m () () () ∧ ¬ ImproperResourceControl (x.protocol m) ()
) :=
CWE.PackageBoundary.reliance_without_loss

end VulnologyTests.Proofs.PackageScopeControl
