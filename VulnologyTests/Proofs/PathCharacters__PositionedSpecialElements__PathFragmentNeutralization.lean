import Vulnology.CWE.PathCharacters
import Vulnology.Mod.PositionedSpecialElements
import Vulnology.CWE.PathFragmentNeutralization

namespace VulnologyTests.Proofs.PathCharacters__PositionedSpecialElements__PathFragmentNeutralization

theorem case_42_to_162_source_span : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  PathFragmentInterpretation paths flow q (PathSpellingSyntax.Trailing '.' 1) flow.Trailing →
  TrailingDotPathInput paths q → TrailingSpecialElementNeutralization flow q
) :=
open CWE in fun paths flow q binding bad => binding.positioned (fun f shape => by
  obtain ⟨_,_,n,bound,chars⟩ := shape
  simpa [chars] using bound) bad

theorem case_42_162_without_origin_trace : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  TrailingDotPathInput paths q → (∀ position wire outcome, ¬ flow.unneutralized q position wire outcome) → ¬ TrailingSpecialElementNeutralization flow q
) :=
open CWE in fun _ _ _ _ noTrace => PositionedSpecialElements.no_trace noTrace

theorem case_46_to_162_source_span : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  PathFragmentInterpretation paths flow q (PathSpellingSyntax.Trailing ' ' 1) flow.Trailing →
  TrailingSpacePathInput paths q → TrailingSpecialElementNeutralization flow q
) :=
open CWE in fun paths flow q binding bad => binding.positioned (fun f shape => by
  obtain ⟨_,_,n,bound,chars⟩ := shape
  simpa [chars] using bound) bad

theorem case_46_162_without_origin_trace : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  TrailingSpacePathInput paths q → (∀ position wire outcome, ¬ flow.unneutralized q position wire outcome) → ¬ TrailingSpecialElementNeutralization flow q
) :=
open CWE in fun _ _ _ _ noTrace => PositionedSpecialElements.no_trace noTrace

theorem case_43_to_163_source_span : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  PathFragmentInterpretation paths flow q (PathSpellingSyntax.Trailing '.' 2) flow.Trailing →
  MultipleTrailingDotPathInput paths q → MultipleTrailingSpecialElementNeutralization flow q
) :=
open CWE in fun paths flow q binding bad => binding.positioned (fun f shape => by
  obtain ⟨_,_,n,bound,chars⟩ := shape
  simpa [chars] using bound) bad

theorem case_43_163_without_origin_trace : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  MultipleTrailingDotPathInput paths q → (∀ position wire outcome, ¬ flow.unneutralized q position wire outcome) → ¬ MultipleTrailingSpecialElementNeutralization flow q
) :=
open CWE in fun _ _ _ _ noTrace => PositionedSpecialElements.no_trace noTrace

theorem case_45_to_165_source_span : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  PathFragmentInterpretation paths flow q (PathSpellingSyntax.Internal '.' 2) flow.Internal →
  MultipleInternalDotPathInput paths q → MultipleInternalSpecialElementNeutralization flow q
) :=
open CWE in fun paths flow q binding bad => binding.positioned (fun f shape => by
  obtain ⟨_,_,n,bound,chars⟩ := shape
  simpa [chars] using bound) bad

theorem case_45_165_without_origin_trace : (
open CWE in ∀ {Q R : Type} (paths : PathSpellingInput Q R) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  MultipleInternalDotPathInput paths q → (∀ position wire outcome, ¬ flow.unneutralized q position wire outcome) → ¬ MultipleInternalSpecialElementNeutralization flow q
) :=
open CWE in fun _ _ _ _ noTrace => PositionedSpecialElements.no_trace noTrace

end VulnologyTests.Proofs.PathCharacters__PositionedSpecialElements__PathFragmentNeutralization
