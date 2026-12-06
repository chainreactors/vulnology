import Vulnology.CWE.PathRoots
import Vulnology.Mod.PositionedSpecialElements

namespace VulnologyTests.Proofs.PathRoots__PositionedSpecialElements

theorem case_37_leading_root_source_trace : (
open CWE in ∀ {Q R D : Type} (paths : RootedPathInput Q R D) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  flow.elements.flow.inScope q → flow.elements.received q → flow.source q = (paths.source q).toList →
  (∀ directive, paths.parseSource (paths.source q) = some directive → directive.anchor = .slash →
    (paths.source q).toList[0]? = some '/') → flow.specialToken q '/' →
  (∀ directive name target, paths.applied q directive name target → directive.anchor = .slash →
    paths.restriction.Escape q name target → flow.unneutralized q 0 name (some target)) →
  SlashAbsolutePathTraversal paths q → LeadingSpecialElementNeutralization flow q
) :=
open CWE in fun paths flow q scope received same parsed special attributed ⟨_,directive,name,target,root,applied,escape⟩ => by
  have first := parsed directive (paths.sourceBinding q directive name target applied) root
  refine ⟨scope,received,[0],name,some target,by decide,by decide,?_,0,by simp,attributed directive name target applied root escape⟩
  intro p member
  have zero : p = 0 := by simpa using member
  subst p
  exact ⟨⟨'/',same ▸ first,special⟩,by simp [PositionedSpecialElements.Leading]⟩

theorem case_37_no_leading_origin_effect : (
open CWE in ∀ {Q R D : Type} (paths : RootedPathInput Q R D) (flow : PositionedSpecialElements Q String R Char) (q : Q),
  SlashAbsolutePathTraversal paths q → (∀ p w result, ¬ flow.unneutralized q p w result) → ¬ LeadingSpecialElementNeutralization flow q
) :=
open CWE in fun _ _ _ _ noTrace => PositionedSpecialElements.no_trace noTrace

end VulnologyTests.Proofs.PathRoots__PositionedSpecialElements
