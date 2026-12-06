import Vulnology.CWE.PathSpelling
import Vulnology.Mod.PositionedSpecialElements
import Vulnology.CWE.PathFragmentNeutralization

namespace VulnologyTests.Proofs.PathSpelling__PositionedSpecialElements__PathFragmentNeutralization

theorem case_49_to_162_source_span : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  PathFragmentInterpretation paths flow q (PathSpellingSyntax.Trailing '/' 1) flow.Trailing →
  TrailingSlashPathInput paths q → TrailingSpecialElementNeutralization flow q
) :=
open CWE in fun paths flow q binding bad => binding.positioned (fun f shape => by
  obtain ⟨_,_,n,bound,chars⟩ := shape
  simpa [chars] using bound) bad

theorem case_49_162_without_origin_trace : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  TrailingSlashPathInput paths q → (∀ position wire outcome, ¬ flow.unneutralized q position wire outcome) → ¬ TrailingSpecialElementNeutralization flow q
) :=
open CWE in fun _ _ _ _ noTrace => PositionedSpecialElements.no_trace noTrace

theorem case_54_to_162_source_span : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  PathFragmentInterpretation paths flow q (PathSpellingSyntax.Trailing '\\' 1) flow.Trailing →
  TrailingBackslashPathInput paths q → TrailingSpecialElementNeutralization flow q
) :=
open CWE in fun paths flow q binding bad => binding.positioned (fun f shape => by
  obtain ⟨_,_,n,bound,chars⟩ := shape
  simpa [chars] using bound) bad

theorem case_54_162_without_origin_trace : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  TrailingBackslashPathInput paths q → (∀ position wire outcome, ¬ flow.unneutralized q position wire outcome) → ¬ TrailingSpecialElementNeutralization flow q
) :=
open CWE in fun _ _ _ _ noTrace => PositionedSpecialElements.no_trace noTrace

theorem case_52_to_163_source_span : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  PathFragmentInterpretation paths flow q (PathSpellingSyntax.Trailing '/' 2) flow.Trailing →
  MultipleTrailingSlashPathInput paths q → MultipleTrailingSpecialElementNeutralization flow q
) :=
open CWE in fun paths flow q binding bad => binding.positioned (fun f shape => by
  obtain ⟨_,_,n,bound,chars⟩ := shape
  simpa [chars] using bound) bad

theorem case_52_163_without_origin_trace : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  MultipleTrailingSlashPathInput paths q → (∀ position wire outcome, ¬ flow.unneutralized q position wire outcome) → ¬ MultipleTrailingSpecialElementNeutralization flow q
) :=
open CWE in fun _ _ _ _ noTrace => PositionedSpecialElements.no_trace noTrace

theorem case_53_to_165_source_span : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  PathFragmentInterpretation paths flow q (PathSpellingSyntax.Internal '\\' 2) flow.Internal →
  MultipleInternalBackslashPathInput paths q → MultipleInternalSpecialElementNeutralization flow q
) :=
open CWE in fun paths flow q binding bad => binding.positioned (fun f shape => by
  obtain ⟨_,_,n,bound,chars⟩ := shape
  simpa [chars] using bound) bad

theorem case_53_165_without_origin_trace : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  MultipleInternalBackslashPathInput paths q → (∀ position wire outcome, ¬ flow.unneutralized q position wire outcome) → ¬ MultipleInternalSpecialElementNeutralization flow q
) :=
open CWE in fun _ _ _ _ noTrace => PositionedSpecialElements.no_trace noTrace

theorem case_50_to_161_source_span : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  PathFragmentInterpretation paths flow q (PathSpellingSyntax.Leading '/' 2) flow.Leading →
  MultipleLeadingSlashPathInput paths q → MultipleLeadingSpecialElementNeutralization flow q
) :=
open CWE in fun paths flow q binding bad => binding.positioned (fun f shape => by
  obtain ⟨_,_,n,bound,chars⟩ := shape
  simpa [chars] using bound) bad

theorem case_50_161_without_origin_trace : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  MultipleLeadingSlashPathInput paths q → (∀ position wire outcome, ¬ flow.unneutralized q position wire outcome) → ¬ MultipleLeadingSpecialElementNeutralization flow q
) :=
open CWE in fun _ _ _ _ noTrace => PositionedSpecialElements.no_trace noTrace

end VulnologyTests.Proofs.PathSpelling__PositionedSpecialElements__PathFragmentNeutralization
