import Vulnology.CWE.CookieOperationTransfer

namespace VulnologyTests.Proofs.CookieOperationTransfer

theorem case_565_to_669 : (
open CWE in ∀ {U V I X G A B : Type} {m : CookieOperation U V I X} {i : I} {t : SphereTransfer G A (Option V) B} {sphere : G} {actor : A} {op : B} (bad : RelianceOnCookieWithoutUserValidation m i) (imported : t.product = t.destination) (distinct : t.origin ≠ t.destination) (received : m.performed i → t.crossed (m.setting i)) (control : ∀ j, m.relies i j → ¬ t.control.provided false sphere actor (m.setting i) op) (grants : m.performed i → t.control.provided true sphere actor (m.setting i) op) (intent : m.validFor m.user (m.setting i) = some false → t.control.intended true sphere actor (m.setting i) op = some false), IncorrectResourceTransferBetweenSpheres t
) :=
by intros; apply CWE.CookieOperation.to_transfer <;> assumption

end VulnologyTests.Proofs.CookieOperationTransfer
