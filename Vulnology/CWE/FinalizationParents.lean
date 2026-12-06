import Vulnology.CWE.ObjectFinalization
import Vulnology.CWE.ResourceReleaseRules

namespace CWE.ObjectFinalization

/-- A missing invocation implies an outstanding release only for a due,
previously acquired resource whose release would have called an associated
finalizer after this access. The observation may extend past method return. -/
theorem missing_release {O F T : Type} {h : ObjectFinalization O F} {o : O} {i : Nat}
    (r : ResourceRelease O T) (t : T) (bad : UseOfObjectWithoutInvokingDestructor h o i)
    (scope : r.history.inScope o t) (due : r.releaseDue o t)
    (acquired : ∃ a, r.history.AtOrBefore a t ∧ r.history.acquired o a)
    (ended : ∃ e, r.history.before e t ∧ r.history.lifetimeEnded o e)
    (releaseCalls : ∀ time, r.history.AtOrBefore time t → r.history.released o time → h.CalledAfter o i) :
    MissingResourceRelease r o t := by
  refine ⟨scope,due,acquired,ended,?_⟩
  rintro ⟨time,prior,completed⟩
  exact bad.2.2 (releaseCalls time prior completed)

theorem caller_released {O F T : Type} {h : ObjectFinalization O F} {o : O} {i : Nat}
    (r : ResourceRelease O T) (t : T) (bad : UseOfObjectWithoutInvokingDestructor h o i)
    (released : ∃ u, r.history.AtOrBefore u t ∧ r.history.released o u) :
    UseOfObjectWithoutInvokingDestructor h o i ∧ ¬ MissingResourceRelease r o t :=
  ⟨bad, completedRelease_excludes_missingResourceRelease released⟩

end CWE.ObjectFinalization
