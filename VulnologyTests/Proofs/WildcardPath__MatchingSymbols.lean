import Vulnology.CWE.WildcardPath
import Vulnology.Mod.MatchingSymbols

namespace VulnologyTests.Proofs.WildcardPath__MatchingSymbols

theorem case_56_attributed_wildcard_selection : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (pattern : MatchingSymbols Q String R Char R) (q : Q),
  pattern.observed.elements.flow.inScope q → pattern.observed.elements.received q →
  (∀ (f : PathFragment) name target, f.value = ['*'] → paths.applied q f name target → paths.admitted q name →
    pattern.observed.elements.flow.produced q name ∧ pattern.observed.elements.special q name ∧
    pattern.observed.elements.flow.interpret name (some target) ∧
    ∃ observation use, pattern.observed.observes q name (some target) observation ∧ use ∈ observation.uses ∧
      use.fragment.spelling = ['*'] ∧ use.fragment.Valid observation.extent ∧ target ∈ use.effect.selected) →
  (∀ f name target, paths.applied q f name target →
    pattern.observed.elements.intended q (some target) → paths.reference.intended q target) →
  (∀ (use : SyntaxUse Char (MatchEffect R)) target, use.fragment.spelling = ['*'] → target ∈ use.effect.selected →
    ¬ paths.reference.intended q target → pattern.mustNeutralize q use) →
  WildcardPathInput paths q → ImproperMatchingSymbolNeutralization pattern q
) :=
open CWE in fun paths pattern q scope received parsed intended obligation ⟨_,f,name,target,star,applied,admitted,outside⟩ => by
  obtain ⟨produced,special,meaning,obs,use,observed,member,spelling,span,selected⟩ :=
    parsed f name target star applied admitted
  exact ⟨scope,received,name,some target,obs,⟨produced,special,meaning,fun h => outside (intended f name target applied h)⟩,
    observed,use,member,span,obligation use target spelling selected outside⟩

end VulnologyTests.Proofs.WildcardPath__MatchingSymbols
