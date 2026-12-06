import Vulnology.CWE.FileLinkRace

namespace VulnologyTests.Proofs.FileLinkRace

theorem case_363_to_367 : (
open CWE TransitionSystem.History in
∀ {S E N T O L : Type} {p : CheckedResourceUse S E N T} {f : FileLinkChange S E N T O L} {s : S}, RaceConditionEnablingLinkFollowing p f s → (∀ (a : Move S E) n t l o, p.reliesOn a.before a.event a.after n t → f.accessedThrough a n l o → ¬ f.intended n t o → ¬ p.conclusionHolds a.before n t) → TimeOfCheckUseRace p s
) :=
CWE.FileLinkChange.to_367

theorem case_363_distinct_objects : (
open CWE TransitionSystem.History in
∀ {S E N T O L : Type} {p : CheckedResourceUse S E N T} {f : FileLinkChange S E N T O L} {s : S}, ∀ w : f.Occurrence p s, w.original ≠ w.target
) :=
CWE.FileLinkChange.Occurrence.different_target

theorem case_363_no_installation : (
open CWE TransitionSystem.History in
∀ {S E N T O L : Type} {p : CheckedResourceUse S E N T} {f : FileLinkChange S E N T O L} {s : S}, (∀ move n original link, ¬ f.replaces move n original link) → ¬ RaceConditionEnablingLinkFollowing p f s
) :=
fun stable => CWE.FileLinkChange.no_replacement stable _

theorem case_363_intended_access : (
open CWE TransitionSystem.History in
∀ {S E N T O L : Type} {p : CheckedResourceUse S E N T} {f : FileLinkChange S E N T O L} {s : S}, (∀ (a : Move S E) n t l o, p.reliesOn a.before a.event a.after n t → f.accessedThrough a n l o → f.intended n t o) → ¬ RaceConditionEnablingLinkFollowing p f s
) :=
fun bound => CWE.FileLinkChange.intended_access bound _

end VulnologyTests.Proofs.FileLinkRace
