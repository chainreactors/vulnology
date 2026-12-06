import Vulnology.CWE.ResourceLifetime
import Vulnology.CWE.CWE404ResourceRelease

/-! CWE-772, Base. An acquired resource outlives its effective lifetime and
release deadline without a completed release. Future cleanup is not evidence
that release had already happened at this observation. -/
namespace CWE

abbrev MissingResourceRelease (r : ResourceRelease Resource Moment)
    (resource : Resource) (observed : Moment) : Prop :=
  r.history.inScope resource observed ∧ r.releaseDue resource observed ∧
    (∃ acquired, r.history.AtOrBefore acquired observed ∧ r.history.acquired resource acquired) ∧
    (∃ ended, r.history.before ended observed ∧ r.history.lifetimeEnded resource ended) ∧
    ¬ ∃ released, r.history.AtOrBefore released observed ∧ r.history.released resource released

theorem missingResourceRelease_implies_improperResourceRelease
    {r : ResourceRelease Resource Moment} {resource : Resource} {observed : Moment}
    (h : MissingResourceRelease r resource observed) : ImproperResourceRelease r resource observed := by
  refine ⟨h.1, h.2.1, ?_⟩
  rintro ⟨released, prior, completed, _⟩
  exact h.2.2.2.2 ⟨released, prior, completed⟩

theorem completedRelease_excludes_missingResourceRelease
    {r : ResourceRelease Resource Moment} {resource : Resource} {observed : Moment}
    (completed : ∃ released, r.history.AtOrBefore released observed ∧
      r.history.released resource released) : ¬ MissingResourceRelease r resource observed :=
  fun h => h.2.2.2.2 completed

end CWE
