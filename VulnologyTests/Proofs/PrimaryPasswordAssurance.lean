import Vulnology.CWE.PrimaryPasswordAssurance

namespace VulnologyTests.Proofs.PrimaryPasswordAssurance

theorem case_309_weak_authentication_conditions : (
open CWE CWE.AuthenticationMethodUse in
∀ {S I E M : Type} {a : Authentication S I E} {password : M → Prop} {calls : S → List (Role × M)} {s},
  PasswordPrimaryAuthentication (atIdentityCheck a password calls) s →
  (WeakAuthentication a s ↔ a.check s = some true ∧ ¬ a.Proven s)
) :=
@CWE.AuthenticationMethodUse.password_primary_weak_iff

end VulnologyTests.Proofs.PrimaryPasswordAssurance
