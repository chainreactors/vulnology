import Vulnology.CWE.BrowserStorageModel

namespace VulnologyTests.Proofs.BrowserStorageModel

theorem case_525_to_524_affected_page_part_retained_and_readable : (
open CWE in ∀ {O P F E C I A S : Type} (policy : BrowserCachingPolicy O P F E)
    (cache : CachedInformation O C I A S) (entryFor : P → F → C → Prop) o,
  (∀ page part use, policy.actualPage o page → policy.associated page part → policy.usedPolicy o page part use →
    (match use with | .omitted => True | .applied extent => ¬ policy.appropriate page part extent) →
    ∃ entry, entryFor page part entry ∧ cache.usedCache o entry) →
  (∀ page part entry, entryFor page part entry → cache.usedCache o entry →
    ∃ info, cache.content.SensitiveAt o entry info) →
  (∀ page part entry, entryFor page part entry → cache.usedCache o entry →
    ∃ actor sphere, cache.actorSphere entry actor = some sphere ∧ sphere ≠ cache.intendedSphere entry ∧ cache.readable o entry actor) →
  InappropriateBrowserCachingPolicy policy o → SensitiveInformationInReadableCache cache o
) :=
by
  intro O P F E C I A S policy cache entryFor o retained sensitive access
  rintro ⟨page, part, use, _, actual, associated, used, wrong⟩
  obtain ⟨entry, source, stored⟩ := retained page part use actual associated used wrong
  obtain ⟨info, classified⟩ := sensitive page part entry source stored
  obtain ⟨actor, sphere, membership, outside, readable⟩ := access page part entry source stored
  exact ⟨entry, info, actor, sphere, classified, stored, membership, outside, readable⟩

end VulnologyTests.Proofs.BrowserStorageModel
