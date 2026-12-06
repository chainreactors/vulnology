import Vulnology.CWE.AuthenticationFactorModel
import Vulnology.CWE.AuthenticationFactorProtocol
import VulnologyExamples.AuthenticationExamples

namespace CWE.AuthenticationFactorExamples

open AuthenticationProtocol AuthenticationFactorProtocol

abbrev factors (run : Request → List Proof → Option Bool) : AuthenticationFactors Request Proof Kind where
  inScope := fun _ => True
  algorithmUsed := fun _ => True
  multipleRequired := fun _ => True
  sufficient := fun request basis => ∃ supplied,
    run request supplied = some true ∧ verifiedProofs request supplied = basis
  kind := fun _ proof => proof.kind

theorem repaired_excludes_single_factor (request) :
    ¬ SingleFactorAuthentication (factors AuthenticationFactorProtocol.repaired) request := by
  apply distinctRequiredFactors_excludes_singleFactorAuthentication
  rintro basis ⟨supplied, sufficient, collected⟩
  have accepted : decide (distinctUsable request supplied) = true := Option.some.inj sufficient
  rcases of_decide_eq_true accepted with ⟨first, firstIn, second, secondIn, firstUsable, secondUsable, different⟩
  refine ⟨first, second, ?_, ?_, different⟩
  · rw [← collected]
    exact List.mem_filter.mpr ⟨firstIn, decide_eq_true_iff.mpr firstUsable⟩
  · rw [← collected]
    exact List.mem_filter.mpr ⟨secondIn, decide_eq_true_iff.mpr secondUsable⟩

abbrev password : Proof := ⟨.knowledge, ⟨11, 7, 13, true⟩⟩
abbrev token : Proof := { password with kind := .possession }
abbrev invalidToken : Proof := { token with credential := { token.credential with verified := false } }
abbrev staleToken : Proof := { token with credential := { token.credential with challenge := 12 } }
abbrev otherIdentityToken : Proof := { token with credential := { token.credential with subject := 9 } }
abbrev otherIssuerToken : Proof := { token with credential := { token.credential with issuer := 10 } }

theorem single_factor_is_308 : SingleFactorAuthentication (factors singleFactor) AuthenticationExamples.authentic := by
  refine ⟨trivial, trivial, trivial, [password], ⟨[password], rfl, rfl⟩, password, by simp, ?_⟩
  intro factor member
  simpa using congrArg Proof.kind (List.mem_singleton.mp member)

theorem credential_counting_is_308 :
    SingleFactorAuthentication (factors countCredentials) AuthenticationExamples.authentic := by
  refine ⟨trivial, trivial, trivial, [password, password], ⟨[password, password], rfl, rfl⟩,
    password, by simp, ?_⟩
  intro factor member
  have same : factor = password := by simpa using member
  exact congrArg Proof.kind same

theorem unchecked_kind_is_308 :
    SingleFactorAuthentication (factors kindsOnly) AuthenticationExamples.authentic := by
  refine ⟨trivial, trivial, trivial, [password], ⟨[password, invalidToken], rfl, rfl⟩,
    password, by simp, ?_⟩
  intro factor member
  simpa using congrArg Proof.kind (List.mem_singleton.mp member)

theorem distinct_valid_factors_accepted :
    AuthenticationFactorProtocol.repaired AuthenticationExamples.authentic [password, token] = some true := rfl

theorem duplicate_factor_rejected :
    AuthenticationFactorProtocol.repaired AuthenticationExamples.authentic [password, password] = some false := rfl

theorem same_class_rejected (request proofs) (kind : Kind)
    (same : ∀ proof, proof ∈ proofs → proof.kind = kind) :
    AuthenticationFactorProtocol.repaired request proofs = some false := by
  have insufficient : ¬ distinctUsable request proofs := by
    rintro ⟨first, firstIn, second, secondIn, _, _, different⟩
    exact different ((same first firstIn).trans (same second secondIn).symm)
  simp [AuthenticationFactorProtocol.repaired, insufficient]

theorem wrong_verifier_result_rejected :
    AuthenticationFactorProtocol.repaired AuthenticationExamples.authentic [password, invalidToken] = some false := rfl

theorem stale_factor_rejected :
    AuthenticationFactorProtocol.repaired AuthenticationExamples.authentic [password, staleToken] = some false := rfl

theorem other_identity_factor_rejected :
    AuthenticationFactorProtocol.repaired AuthenticationExamples.authentic [password, otherIdentityToken] = some false := rfl

theorem other_issuer_factor_rejected :
    AuthenticationFactorProtocol.repaired AuthenticationExamples.authentic [password, otherIssuerToken] = some false := rfl

theorem empty_factors_rejected (request) : AuthenticationFactorProtocol.repaired request [] = some false := rfl

theorem optional_context_no_308 (run : Request → List Proof → Option Bool) (request) :
    ¬ SingleFactorAuthentication { factors run with multipleRequired := fun _ => False } request :=
  fun h => h.2.2.1

theorem unused_algorithm_no_308 (run : Request → List Proof → Option Bool) (request) :
    ¬ SingleFactorAuthentication { factors run with algorithmUsed := fun _ => False } request := fun h => h.2.1

theorem no_sufficient_basis_no_308 (request) :
    ¬ SingleFactorAuthentication (factors (fun _ _ => some false)) request := by
  rintro ⟨_, _, _, _, ⟨_, impossible, _⟩, _⟩
  cases impossible

theorem empty_basis_alone_not_single_factor (request) :
    ¬ SingleFactorAuthentication
      { factors singleFactor with sufficient := fun _ basis => basis = [] } request := by
  rintro ⟨_, _, _, _, empty, _, member, _⟩
  rw [empty] at member
  exact List.not_mem_nil member

end CWE.AuthenticationFactorExamples
