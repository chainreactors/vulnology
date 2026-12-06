import Vulnology.CWE.FinalizationParents

namespace VulnologyTests.Proofs.FinalizationParents

theorem case_1091_to_772 : (
open CWE in ∀ {O F T : Type} {h : ObjectFinalization O F} {o : O} {i : Nat} (r : ResourceRelease O T) (t : T), UseOfObjectWithoutInvokingDestructor h o i → r.history.inScope o t → r.releaseDue o t → (∃ a, r.history.AtOrBefore a t ∧ r.history.acquired o a) → (∃ e, r.history.before e t ∧ r.history.lifetimeEnded o e) → (∀ u, r.history.AtOrBefore u t → r.history.released o u → h.CalledAfter o i) → MissingResourceRelease r o t
) :=
@CWE.ObjectFinalization.missing_release

theorem case_1091_caller_completes_release : (
open CWE in ∀ {O F T : Type} {h : ObjectFinalization O F} {o : O} {i : Nat} (r : ResourceRelease O T) (t : T), UseOfObjectWithoutInvokingDestructor h o i → (∃ u, r.history.AtOrBefore u t ∧ r.history.released o u) → UseOfObjectWithoutInvokingDestructor h o i ∧ ¬ MissingResourceRelease r o t
) :=
@CWE.ObjectFinalization.caller_released

end VulnologyTests.Proofs.FinalizationParents
