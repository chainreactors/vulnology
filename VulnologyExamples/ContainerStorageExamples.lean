import Vulnology.CWE.ContainerStorageParents

namespace CWE.ContainerStorage.Examples

def plain : Observation := ⟨false,[],true,.disk,false⟩
def card (memberWritable : Bool) : Observation := ⟨true,[⟨1,true,true,false,true,memberWritable⟩],true,.disk,true⟩
def appOnly := {card false with retained := false}
def inMemory := {card false with sink := .memory}
def flush (scope : Scope) : Flush Unit Unit Unit :=
  ⟨fun _ _ _ => scope,fun _ _ => False,fun _ _ _ => False,fun _ _ => False⟩
def portable : CallerSpecification.Standard := ⟨.framework,"Servlet","distributable session"⟩

theorem filtered : plain.session ∧ plain.withoutMarker ∧ ¬ plain.disk := by decide
theorem wrapped : (card false).session ∧ (card false).disk ∧ ¬ (card false).withoutMarker := by decide
theorem writable : ¬ (card true).session ∧ ¬ (card true).disk := by decide
theorem memory : inMemory.session ∧ ¬ inMemory.disk := by decide
theorem application : ¬ appOnly.session ∧ appOnly.disk ∧ (flush .application).scope () () () = .application := by decide

theorem without_requirement : plain.session ∧ ¬ ImproperFollowingOfSpecificationByCaller
    (sessionContract plain.model () portable (fun _ _ _ _ => False)) () :=
  ⟨filtered.1,SpecifiedBehavior.no_requirements_excludes_attribution (fun _ _ _ _ h => h.2)⟩

theorem without_convention : (card false).disk ∧ ¬ InsufficientAdherenceToConventions
    (⟨card false,.sourceCode,[]⟩ : Conventions.Assessment Observation Unit Empty) := by
  refine ⟨wrapped.2.1,?_⟩
  rintro ⟨_,absent,_⟩
  cases absent

theorem routine : (card false).disk ∧ ¬ (flush .session).disrupted (card false).model () () () := by
  exact ⟨wrapped.2.1,fun h => h.2.1⟩

end CWE.ContainerStorage.Examples
