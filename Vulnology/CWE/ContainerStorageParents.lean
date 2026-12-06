import Vulnology.CWE.ContainerStorage
import Vulnology.Mod.CallerSpecification
import Vulnology.Mod.SourceConventions

namespace CWE.ContainerStorage

/-- The session obligation must be independently required of this caller,
standard and use. Successful retention alone imposes no portable-session rule. -/
def sessionContract (m : Model E C S A O) (c : C) (std : CallerSpecification.Standard)
    (required : E → S → A → CallerSpecification.Standard → Prop) :
    CallerSpecification.Model E S A O CallerSpecification.Standard where
  behavior actual := {
    inScope := fun _ => actual = std
    specified := fun _ _ _ => True
    performs := fun e s a o => m.retained e c s a o
    conforms := fun _ _ _ o => m.writable c o ≠ some false }
  required e s a authority actual := authority = actual.origin ∧ required e s a actual

theorem to_573 {m : Model E C S A O} {e c s a o} {std : CallerSpecification.Standard}
    {required : E → S → A → CallerSpecification.Standard → Prop}
    (bad : NonSerializableObjectStoredInSession m e c s a o) (applies : required e s a std) :
    ImproperFollowingOfSpecificationByCaller (sessionContract m c std required) e := by
  exact ⟨std.origin,std,rfl,s,a,o,⟨trivial,rfl,applies⟩,bad.1,fun permitted => permitted bad.2⟩

def diskSites (e : Observation) : List Unit := if e.disk then [()] else []

def diskConvention := Conventions.reportedRule "serializable-container-disk-values" .general diskSites

theorem to_1076 (a : Conventions.Assessment Observation Unit Empty) (approved : diskConvention ∈ a.approved)
    (bad : a.artifact.disk) : InsufficientAdherenceToConventions a :=
  ⟨_,approved,rfl,(Conventions.reportedRule_violated_iff ..).mpr (by simp [diskSites,bad])⟩

end CWE.ContainerStorage
