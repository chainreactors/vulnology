import Vulnology.CWE.PrimaryPasswordAssurance
import VulnologyExamples.AuthenticationExamples
import Vulnology.Theories.ObservedCall

namespace CWE.AuthenticationMethodUse.Examples

open AuthenticationExamples AuthenticationProtocol

/-- The sole callback is the approved password verifier. The final check
returns that callback's result on this same request. -/
private def gate (verify : Request → Option Bool) (req : Request) :=
  ObservedCall.run (fun _ : Role × Unit => verify req) (fun check => check (.primary, ()))

abbrev identityCheck (verify : Request → Option Bool) := authentication (fun req => (gate verify req).1)

abbrev passwordUse (verify : Request → Option Bool) :=
  atIdentityCheck (identityCheck verify) (fun _ : Unit => True) (fun req => (gate verify req).2)

private theorem used_when_applicable {verify req} (applies : (identityCheck verify).Applies req) :
    PasswordPrimaryAuthentication (passwordUse verify) req :=
  ⟨applies, (), List.Mem.head _, trivial⟩

theorem supported_password_primary :
    PasswordPrimaryAuthentication (passwordUse repaired) authentic ∧
    ¬ WeakAuthentication (identityCheck repaired) authentic :=
  ⟨used_when_applicable ⟨⟨trivial, trivial, Or.inl rfl⟩, 7, rfl⟩, repaired_excludes_1390 authentic⟩

theorem unsupported_password_primary :
    PasswordPrimaryAuthentication (passwordUse subjectOnly) invalidProof ∧
    WeakAuthentication (identityCheck subjectOnly) invalidProof :=
  ⟨used_when_applicable subject_without_verified_proof.1, subject_without_verified_proof⟩

end CWE.AuthenticationMethodUse.Examples
