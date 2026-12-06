import Vulnology.Mod.ResourceNames
import Vulnology.CWE.SpecialElementModel

namespace CWE.ResourceNaming

/-- CWE-74 requires the actual name to be the constructed downstream wire.
A witness of identifier use and failed restriction alone does not establish
special-element semantics or a changed interpretation. -/
theorem changed_interpretation {m : ResourceNaming O I N R} {o i n}
    (s : SpecialElementFlow I N V) (bad : m.identifierFailure o i n)
    (scope : m.reference.inScope o → s.flow.inScope i)
    (received : m.received o i → s.received i ∧ s.externallyInfluenced i)
    (emitted : m.identifier o i n → m.reference.supplied o n → s.constructed i ∧ s.flow.produced i n)
    (special : s.special i n) (meaning : Option V) (actual : s.flow.interpret n meaning)
    (changed : ¬ s.intended i meaning) : DownstreamInjection s i := by
  obtain ⟨got,external⟩ := received bad.2.1
  obtain ⟨built,wire⟩ := emitted bad.2.2.1 bad.2.2.2.2.1
  exact ⟨⟨scope bad.1,got,n,meaning,wire,special,actual,changed⟩,external,built⟩

namespace Examples

def consumer (special : Bool) : SpecialElementFlow Unit Unit Bool :=
  ⟨⟨fun _ => True,fun _ _ => True,fun _ v => v = some true,fun _ _ => True⟩,
    fun _ => True,fun _ => True,fun _ => True,fun _ _ => special = true,fun _ v => v = some false⟩

theorem interpreted (recognized : Bool) (h : recognized = true) :
    ImproperControlOfResourceIdentifiers (names true true none none) () ∧ DownstreamInjection (consumer recognized) () := by
  obtain ⟨i,n,defect⟩ := possible_outside.2
  exact ⟨possible_outside.2, changed_interpretation (consumer recognized) defect (fun _ => trivial)
    (fun _ => ⟨trivial,trivial⟩) (fun _ _ => ⟨trivial,trivial⟩) h (some true) rfl
    (by change some true ≠ some false; decide)⟩

theorem returned_without_downstream :
    ∃ s : SpecialElementFlow Unit Unit Bool, ImproperRestrictionOfResourceNames (names false true none none) () ∧
      (∀ wire, ¬ s.flow.produced () wire) ∧ ¬ DownstreamInjection s () := by
  let s : SpecialElementFlow Unit Unit Bool :=
    ⟨⟨fun _ => True,fun _ _ => False,fun _ _ => False,fun _ _ => True⟩,
      fun _ => True,fun _ => True,fun _ => False,fun _ _ => False,fun _ _ => False⟩
  exact ⟨s,built_only.1,fun _ => id,fun bad => bad.2.2⟩

theorem ordinary : ImproperControlOfResourceIdentifiers (names true true none none) () ∧
    ¬ DownstreamInjection (consumer false) () := by
  refine ⟨possible_outside.2,?_⟩
  rintro ⟨⟨_,_,_,_,_,token,_⟩,_,_⟩
  cases token

end Examples
end CWE.ResourceNaming
