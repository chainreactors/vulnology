import Vulnology.CWE.SphereDefinition
import Vulnology.CWE.CWE664ResourceControl

namespace CWE.SphereDefinition

variable {O A C M R B : Type}

theorem to_lifecycle {m : SphereDefinition O A C M R B} {o : O} {p : ResourceProtocol S E R} {initial : S}
    (bad : ExternalInfluenceOfSphereDefinition m o)
    (link : ∀ a x y member r b, m.external o a → m.alters o a x y member r b →
      ∃ events final, TransitionSystem.Runs p.step initial events final ∧ p.inScope final r ∧ ¬ p.controlled final r) :
    ImproperResourceControl p initial := by
  obtain ⟨a,x,y,member,r,b,ext,change⟩ := bad
  obtain ⟨events,final,reached,scope,uncontrolled⟩ := link a x y member r b ext change
  exact ⟨events,final,reached,fun safe => uncontrolled (safe r scope)⟩

theorem preserved_lifecycle {m : SphereDefinition O A C M R B} {o : O} {p : ResourceProtocol S E R} {initial : S}
    (bad : ExternalInfluenceOfSphereDefinition m o) (start : p.Safe initial)
    (preserves : ∀ s e t, p.step s e t → p.Safe s → p.Safe t) :
    ExternalInfluenceOfSphereDefinition m o ∧ ¬ ImproperResourceControl p initial :=
  ⟨bad, resourceInvariant_excludes_improperResourceControl p start preserves⟩

end CWE.SphereDefinition
