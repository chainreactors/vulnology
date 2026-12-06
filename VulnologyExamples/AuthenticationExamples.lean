import Vulnology.CWE.AuthenticationModel
import Vulnology.CWE.AuthenticationProtocol

namespace CWE.AuthenticationExamples

open AuthenticationProtocol

abbrev authentication (run : Request → Option Bool) : Authentication Request Nat (Option Credential) where
  inScope := fun _ => True
  reached := fun _ => True
  required := fun request => request.identityRequired = true ∨ request.costly = true
  claimed := Request.claim
  evidence := Request.credential
  supports := supports
  check := run

abbrev critical (run : Request → Option Bool) : CriticalAuthentication Request Nat (Option Credential) Request where
  authentication := authentication run
  functionality := id
  requiresProvableIdentity := fun request => request.identityRequired = true
  significantResources := fun request => request.costly = true

instance (run : Request → Option Bool) (request : Request) :
    Decidable ((authentication run).Proven request) := inferInstanceAs (Decidable (valid request))

theorem repaired_correct (request) :
    Decision.Correct ((authentication repaired).Proven request) ((authentication repaired).check request) :=
  Decision.correct_decide (valid request)

theorem repaired_sufficient (request) : (authentication repaired).CheckSufficient request :=
  Decision.correct_implies_sound (repaired_correct request)

theorem repaired_excludes_287 (request) : ¬ ImproperAuthentication (authentication repaired) request :=
  sufficientAuthentication_excludes_improperAuthentication (repaired_sufficient request)

theorem repaired_excludes_1390 (request) : ¬ WeakAuthentication (authentication repaired) request :=
  fun weak => repaired_excludes_287 request (weakAuthentication_implies_improperAuthentication weak)

theorem repaired_excludes_306 (request) : ¬ MissingCriticalAuthentication (critical repaired) request :=
  performedAuthentication_excludes_missingCriticalAuthentication ⟨decide (valid request), rfl⟩

abbrev authentic : Request := ⟨some 7, 11, 13, some ⟨11, 7, 13, true⟩, true, false⟩
abbrev noEvidence : Request := { authentic with credential := none }
abbrev stale : Request := { authentic with credential := some ⟨11, 7, 12, true⟩ }
abbrev otherIssuer : Request := { authentic with credential := some ⟨10, 7, 13, true⟩ }
abbrev invalidProof : Request := { authentic with credential := some ⟨11, 7, 13, false⟩ }
abbrev otherSubject : Request := { authentic with credential := some ⟨11, 9, 13, true⟩ }

theorem authentic_accepted : repaired authentic = some true := rfl

theorem false_claim_rejected : repaired otherSubject = some false := rfl

theorem missing_proof_rejected : repaired noEvidence = some false := rfl

theorem true_claim_is_not_proof :
    noEvidence.claim = some 7 ∧ ¬ (authentication blindlyAccept).Proven noEvidence ∧
      WeakAuthentication (authentication blindlyAccept) noEvidence := by
  refine ⟨rfl, by decide, ?_⟩
  exact weakAuthentication_iff_unsupported_acceptance.mpr
    ⟨⟨⟨trivial, trivial, Or.inl rfl⟩, 7, rfl⟩, rfl, by decide⟩

theorem missing_check_is_287 : ImproperAuthentication (authentication unchecked) authentic := by
  refine ⟨⟨⟨trivial, trivial, Or.inl rfl⟩, 7, rfl⟩, ?_⟩
  rintro ⟨decision, impossible, _⟩
  cases impossible

theorem missing_check_is_306 : MissingCriticalAuthentication (critical unchecked) authentic :=
  ⟨trivial, trivial, Or.inl rfl, rfl⟩

theorem missing_not_weak (request) : ¬ WeakAuthentication (authentication unchecked) request := by
  rintro ⟨_, ⟨decision, impossible⟩, _⟩
  cases impossible

theorem subject_without_verified_proof : WeakAuthentication (authentication subjectOnly) invalidProof :=
  weakAuthentication_iff_unsupported_acceptance.mpr
    ⟨⟨⟨trivial, trivial, Or.inl rfl⟩, 7, rfl⟩, rfl, by decide⟩

theorem subject_from_wrong_issuer : WeakAuthentication (authentication subjectOnly) otherIssuer :=
  weakAuthentication_iff_unsupported_acceptance.mpr
    ⟨⟨⟨trivial, trivial, Or.inl rfl⟩, 7, rfl⟩, rfl, by decide⟩

theorem subject_from_wrong_context : WeakAuthentication (authentication subjectOnly) stale :=
  weakAuthentication_iff_unsupported_acceptance.mpr
    ⟨⟨⟨trivial, trivial, Or.inl rfl⟩, 7, rfl⟩, rfl, by decide⟩

theorem verified_but_stale : WeakAuthentication (authentication omitChallenge) stale :=
  weakAuthentication_iff_unsupported_acceptance.mpr
    ⟨⟨⟨trivial, trivial, Or.inl rfl⟩, 7, rfl⟩, rfl, by decide⟩

theorem rejecting_is_sufficient (request) : (authentication rejectAll).CheckSufficient request :=
  Decision.rejected_is_sound _

theorem rejected_claim_not_bypass (request) : ¬ ImproperAuthentication (authentication rejectAll) request :=
  sufficientAuthentication_excludes_improperAuthentication (rejecting_is_sufficient request)

theorem false_rejection_is_incomplete :
    ¬ Decision.Correct ((authentication rejectAll).Proven authentic) ((authentication rejectAll).check authentic) := by
  intro correct
  exact Decision.rejected_implies_not_property correct rfl (by decide)

theorem anonymous_missing_critical :
    MissingCriticalAuthentication (critical unchecked) { noEvidence with claim := none } :=
  ⟨trivial, trivial, Or.inl rfl, rfl⟩

theorem anonymous_claim_not_fabricated :
    ¬ ImproperAuthentication (authentication unchecked) { noEvidence with claim := none } := by
  rintro ⟨⟨_, identity, impossible⟩, _⟩
  cases impossible

theorem resource_heavy_missing_authentication :
    MissingCriticalAuthentication (critical unchecked) { noEvidence with identityRequired := false, costly := true } :=
  ⟨trivial, trivial, Or.inr rfl, rfl⟩

theorem noncritical_no_306 :
    ¬ MissingCriticalAuthentication (critical unchecked) { noEvidence with identityRequired := false, costly := false } := by
  rintro ⟨_, _, (impossible | impossible), _⟩ <;> cases impossible

theorem optional_identity_no_287 :
    ¬ ImproperAuthentication (authentication unchecked) { noEvidence with identityRequired := false, costly := false } := by
  rintro ⟨⟨⟨_, _, (impossible | impossible)⟩, _⟩, _⟩ <;> cases impossible

theorem performed_bad_check_not_missing : ¬ MissingCriticalAuthentication (critical subjectOnly) invalidProof :=
  performedAuthentication_excludes_missingCriticalAuthentication ⟨true, rfl⟩

theorem missing_critical_with_claim (request) (h : MissingCriticalAuthentication (critical unchecked) request)
    (claim : ∃ identity, request.claim = some identity) : ImproperAuthentication (authentication unchecked) request :=
  missingCriticalAuthentication_with_claim_implies_improperAuthentication h h.2.2.1 claim

theorem unreached_not_287 (request) :
    ¬ ImproperAuthentication { authentication unchecked with reached := fun _ => False } request := fun h => h.1.1.2.1

theorem outside_scope_not_306 (request) :
    ¬ MissingCriticalAuthentication
      { critical unchecked with authentication := { authentication unchecked with inScope := fun _ => False } } request :=
  fun h => h.1

end CWE.AuthenticationExamples
