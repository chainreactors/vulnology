import Vulnology.CWE.SearchOrder

namespace VulnologyTests.Proofs.SearchOrder

theorem case_426_immutable_order : (
open CWE SearchOrder in ∀ {O C L A R : Type} {m : SearchOrder O C L} {o : O} (path : List L), (∀ c p, m.path o c = some p → p = path) → ∀ (a : SearchPathAuthority O A C) (t : SearchTarget O C L R), ¬ UntrustedSearchPath m a t o
) :=
fun path fixed a t => CWE.SearchOrder.fixed_excludes_external path fixed a t

theorem case_426_contained_targets : (
open CWE SearchOrder in ∀ {O C L A R : Type} {m : SearchOrder O C L} {a : SearchPathAuthority O A C} {t : SearchTarget O C L R} {o : O}, (∀ c l r, t.canSelect o c l r → ¬ t.outsideProduct o l r) → ¬ UntrustedSearchPath m a t o
) :=
fun inside => CWE.SearchOrder.contained inside

theorem case_427_approved_editors : (
open CWE SearchOrder in ∀ {O C L A : Type} {m : SearchOrder O C L} {a : SearchElementAuthority O A L} {o : O}, (∀ actor loc, a.controls o actor loc → a.intended o actor loc ≠ some false) → ¬ UncontrolledSearchPathElement m a o
) :=
fun allowed => CWE.SearchElementAuthority.authorized allowed

end VulnologyTests.Proofs.SearchOrder
