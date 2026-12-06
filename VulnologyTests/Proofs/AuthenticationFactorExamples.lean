import VulnologyExamples.AuthenticationFactorExamples

namespace VulnologyTests.Proofs.AuthenticationFactorExamples

theorem authentication_factor_repaired : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in ∀ request, ¬ SingleFactorAuthentication (factors AuthenticationFactorProtocol.repaired) request
) :=
CWE.AuthenticationFactorExamples.repaired_excludes_single_factor

theorem authentication_factor_single : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in SingleFactorAuthentication (factors singleFactor) AuthenticationExamples.authentic
) :=
CWE.AuthenticationFactorExamples.single_factor_is_308

theorem authentication_factor_credential_count : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in SingleFactorAuthentication (factors countCredentials) AuthenticationExamples.authentic
) :=
CWE.AuthenticationFactorExamples.credential_counting_is_308

theorem authentication_factor_unverified_kind : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in SingleFactorAuthentication (factors kindsOnly) AuthenticationExamples.authentic
) :=
CWE.AuthenticationFactorExamples.unchecked_kind_is_308

theorem authentication_factor_valid_pair : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in AuthenticationFactorProtocol.repaired AuthenticationExamples.authentic [password, token] = some true
) :=
CWE.AuthenticationFactorExamples.distinct_valid_factors_accepted

theorem authentication_factor_same_factor : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in AuthenticationFactorProtocol.repaired AuthenticationExamples.authentic [password, password] = some false
) :=
CWE.AuthenticationFactorExamples.duplicate_factor_rejected

theorem authentication_factor_invalid_proof : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in AuthenticationFactorProtocol.repaired AuthenticationExamples.authentic [password, invalidToken] = some false
) :=
CWE.AuthenticationFactorExamples.wrong_verifier_result_rejected

theorem authentication_factor_stale_proof : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in AuthenticationFactorProtocol.repaired AuthenticationExamples.authentic [password, staleToken] = some false
) :=
CWE.AuthenticationFactorExamples.stale_factor_rejected

theorem authentication_factor_other_identity : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in AuthenticationFactorProtocol.repaired AuthenticationExamples.authentic [password, otherIdentityToken] = some false
) :=
CWE.AuthenticationFactorExamples.other_identity_factor_rejected

theorem authentication_factor_other_issuer : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in AuthenticationFactorProtocol.repaired AuthenticationExamples.authentic [password, otherIssuerToken] = some false
) :=
CWE.AuthenticationFactorExamples.other_issuer_factor_rejected

theorem authentication_factor_empty : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in ∀ request, AuthenticationFactorProtocol.repaired request [] = some false
) :=
CWE.AuthenticationFactorExamples.empty_factors_rejected

theorem authentication_factor_optional : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in ∀ run request, ¬ SingleFactorAuthentication { factors run with multipleRequired := fun _ => False } request
) :=
CWE.AuthenticationFactorExamples.optional_context_no_308

theorem authentication_factor_unused : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in ∀ run request, ¬ SingleFactorAuthentication { factors run with algorithmUsed := fun _ => False } request
) :=
CWE.AuthenticationFactorExamples.unused_algorithm_no_308

theorem authentication_factor_reject_all : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in ∀ request, ¬ SingleFactorAuthentication (factors (fun _ _ => some false)) request
) :=
CWE.AuthenticationFactorExamples.no_sufficient_basis_no_308

theorem authentication_factor_empty_not_single : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in ∀ request, ¬ SingleFactorAuthentication { factors singleFactor with sufficient := fun _ basis => basis = [] } request
) :=
CWE.AuthenticationFactorExamples.empty_basis_alone_not_single_factor

theorem authentication_factor_arbitrary_same_class : (
open CWE CWE.AuthenticationFactorProtocol in ∀ request proofs kind, (∀ proof, proof ∈ proofs → proof.kind = kind) → AuthenticationFactorProtocol.repaired request proofs = some false
) :=
CWE.AuthenticationFactorExamples.same_class_rejected

end VulnologyTests.Proofs.AuthenticationFactorExamples
