import Vulnology.CWE.AuthenticationPaths

/-! CWE-288, Base. Another available path/channel reaches the same
authentication-required functionality and admits it without authentication.
Correctness of the primary implementation is not assumed: both paths may be
broken. This is capability, not a claim of an observed exploitation. -/
namespace CWE

abbrev AlternateAuthenticationPath {Context : Type u}
    (m : AuthenticationPaths Context Path Function) (context : Context) : Prop :=
  m.inScope context ∧ ∃ alternate functionality,
    alternate ≠ m.primary context ∧ m.available context alternate ∧
      m.routes context (m.primary context) functionality ∧ m.routes context alternate functionality ∧
      m.required context functionality ∧ m.admitted context alternate none

theorem noUnauthenticatedAdmission_excludes_alternatePath {Context : Type u}
    {m : AuthenticationPaths Context Path Function} {context}
    (defended : ∀ path, ¬ m.admitted context path none) : ¬ AlternateAuthenticationPath m context := by
  rintro ⟨_, alternate, _, _, _, _, _, _, admitted⟩
  exact defended alternate admitted

end CWE
