import Vulnology.CWE.CWE638CompleteMediation
import Vulnology.CWE.AuthorizationRules

namespace CWE

/-- Project a mediation occurrence into authorization when scope and check
presence refer to the same actor, resource and attempt. -/
theorem mediation_at_iff_missing {m : Mediation A C U R} {a : A} {auth : Authorization A}
    (scope : m.requiresCheck a ↔ auth.Applies a)
    (matching : auth.check a = none ↔ ¬ m.covered a) :
    m.missed a ↔ m.accessed a ∧ MissingAuthorization auth a :=
  ⟨fun h => ⟨h.2.1, scope.mp h.1, matching.mpr h.2.2⟩,
   fun h => ⟨scope.mpr h.2.1, h.1, matching.mp h.2.2⟩⟩

theorem unaccessed_missingCheck_boundary {m : Mediation A C U R} {a : A} {auth : Authorization A}
    (absent : MissingAuthorization auth a) (unused : ¬ m.accessed a) :
    MissingAuthorization auth a ∧ ¬ m.missed a := ⟨absent, fun h => unused h.2.1⟩

end CWE
