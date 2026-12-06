import Vulnology.CWE.MediationAuthorization

namespace VulnologyTests.Proofs.MediationAuthorization

theorem case_638_accessed_missing_parent : (
∀ {A C U R : Type} {m : CWE.Mediation A C U R} {a : A} {auth : CWE.Authorization A}, (m.requiresCheck a ↔ auth.Applies a) → (auth.check a = none ↔ ¬ m.covered a) → (m.missed a ↔ m.accessed a ∧ CWE.MissingAuthorization auth a)
) :=
@CWE.mediation_at_iff_missing

theorem case_638_denied_parent_boundary : (
∀ {A C U R : Type} {m : CWE.Mediation A C U R} {a : A} {auth : CWE.Authorization A}, CWE.MissingAuthorization auth a → ¬ m.accessed a → CWE.MissingAuthorization auth a ∧ ¬ m.missed a
) :=
@CWE.unaccessed_missingCheck_boundary

end VulnologyTests.Proofs.MediationAuthorization
