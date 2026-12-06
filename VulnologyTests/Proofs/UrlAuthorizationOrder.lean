import Vulnology.CWE.UrlAuthorizationOrder

namespace VulnologyTests.Proofs.UrlAuthorizationOrder

theorem case_551_to_696 : (
open CWE CWE.URLAuthorizationOrder in ∀ {R U T : Type} {m : URLAuthorizationOrder R U T} {r : R}, AuthorizationBeforeParsingAndCanonicalization m r → m.canonical.transformation.Applied r → m.sequence.CheckBeforeTransform r → IncorrectBehaviorOrder m.sequence.behaviors
) :=
@CWE.URLAuthorizationOrder.to_order

theorem case_551_to_863 : (
open CWE CWE.URLAuthorizationOrder in ∀ {R U T : Type} {m : URLAuthorizationOrder R U T} {r : R} {d : Bool} {entitled : R → U → Prop}, AuthorizationBeforeParsingAndCanonicalization m r → m.authorization.check r = some d → (m.authorization.access.intended r ↔ entitled r (m.canonical.transformation.output r)) → ¬ (d = true ↔ entitled r (m.canonical.transformation.output r)) → IncorrectAuthorization m.authorization r
) :=
@CWE.URLAuthorizationOrder.to_incorrect

theorem case_551_equivalent_target : (
open CWE CWE.URLAuthorizationOrder in ∀ {R U T : Type} {m : URLAuthorizationOrder R U T} {r : R}, m.canonical.transformation.Applied r → m.canonical.equivalent (m.canonical.transformation.input r) (m.canonical.transformation.output r) ∧ m.canonical.canonical (m.canonical.transformation.output r)
) :=
@CWE.URLAuthorizationOrder.resolved_equivalence

theorem case_551_invariant_policy : (
open CWE CWE.URLAuthorizationOrder in ∀ {R U T : Type} {m : URLAuthorizationOrder R U T} {r : R} {d : Bool} {permit : R → U → Prop}, m.canonical.transformation.Applied r → m.authorization.check r = some d → (m.authorization.access.intended r ↔ permit r (m.canonical.transformation.output r)) → (d = true ↔ permit r (m.canonical.transformation.input r)) → (∀ x y, m.canonical.equivalent x y → (permit r x ↔ permit r y)) → ¬ IncorrectAuthorization m.authorization r
) :=
@CWE.URLAuthorizationOrder.invariant_decision

end VulnologyTests.Proofs.UrlAuthorizationOrder
