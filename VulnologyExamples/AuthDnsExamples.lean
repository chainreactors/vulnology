import Vulnology.CWE.AuthDnsModel
import Vulnology.CWE.AuthDnsProtocol

namespace CWE.AuthDNSExamples

open AuthDNSProtocol

abbrev model (run : Resolver) : ReverseDNSValidation DNSRequest Nat Nat where
  site := {
    inScope := fun _ => True
    received := fun _ => True
    mustValidate := fun _ => True
    check := fun request => (run request).association }
  address := DNSRequest.address
  hostname := fun request => (run request).name
  reverseObserved := fun request address name => ∃ reply,
    request.reverse = some reply ∧ reverseBound request reply ∧ reply.address = address ∧ reply.name = name
  forwardObserved := forward
  trustedResolution := trusted
  usedForSecurity := fun request name => (run request).name = some name
  admitted := fun request => (run request).admitted = true

abbrev good : DNSRequest :=
  ⟨3, 42, 10, 11, 5, [9], [7], some ⟨3, 10, 42, 7, 9, 5, true⟩,
    some ⟨3, 11, 7, [42, 43], 9, 5, true⟩, 99⟩

abbrev unrelatedAddress : DNSRequest := { good with forward := some ⟨3, 11, 7, [99], 9, 5, true⟩ }
abbrev unrelatedRequest : DNSRequest := { good with forward := some ⟨4, 11, 7, [42], 9, 5, true⟩ }
abbrev wrongQuery : DNSRequest := { good with forward := some ⟨3, 99, 7, [42], 9, 5, true⟩ }
abbrev stale : DNSRequest := { good with forward := some ⟨3, 11, 7, [42], 9, 4, true⟩ }
abbrev untrusted : DNSRequest := { good with forward := some ⟨3, 11, 7, [42], 99, 5, true⟩ }
abbrev unobserved : DNSRequest := { good with forward := some ⟨3, 11, 7, [42], 9, 5, false⟩ }

instance (run : Resolver) (request : DNSRequest) : Decidable ((model run).Associated request) :=
  match name : (run request).name with
  | none => isFalse (by
      rintro ⟨_, impossible, _⟩
      change (run request).name = some _ at impossible
      rw [name] at impossible
      cases impossible)
  | some hostname => decidable_of_iff (associated request hostname) (by simp [ReverseDNSValidation.Associated, model, name, associated])

theorem repaired_name (request : DNSRequest) (reply : ReverseReply) (observed : request.reverse = some reply) :
    (repaired request).name = some reply.name := by simp [repaired, observed, emit]

theorem repaired_correct (request : DNSRequest) (reply : ReverseReply) (observed : request.reverse = some reply) :
    (model repaired).validation.Correct request := by
  have name := repaired_name request reply observed
  change Decision.Correct ((model repaired).Associated request) ((repaired request).association)
  simp only [repaired, observed, emit]
  exact ⟨decide (associated request reply.name), rfl, by
    simp [Decision.Agrees, ReverseDNSValidation.Associated, model, name, associated]⟩

theorem repaired_enforced (request : DNSRequest) :
    (model repaired).admitted request → (model repaired).site.check request = some true := by
  intro admitted
  change (repaired request).admitted = true at admitted
  change (repaired request).association = some true
  cases observed : request.reverse with
  | none => simp [repaired, observed] at admitted
  | some reply =>
      simp [repaired, observed, emit] at admitted ⊢
      exact admitted.1

theorem repaired_excludes (request : DNSRequest) : ¬ ImproperReverseDNSAssociation (model repaired) request := by
  rintro ⟨applies, improper⟩
  rcases applies.2 with ⟨name, named, lookup, used⟩
  rcases lookup with ⟨reply, observed, bound, address, same⟩
  exact improper (correctEnforcedDNSCheck_ensures_association (repaired_correct request reply observed) (repaired_enforced request))

theorem observed_name_applies (run : Resolver) (request : DNSRequest) (reply : ReverseReply)
    (present : request.reverse = some reply) (bound : reverseBound request reply)
    (named : (run request).name = some reply.name) : (model run).Applies request :=
  ⟨⟨trivial, trivial, trivial⟩, reply.name, named,
    ⟨reply, present, bound, bound.2.2.1, rfl⟩, named⟩

abbrev reverseAnswer : ReverseReply := ⟨3, 10, 42, 7, 9, 5, true⟩

theorem missing_association_check : ImproperReverseDNSAssociation (model reverseOnly) good := by
  refine ⟨observed_name_applies _ _ reverseAnswer rfl (by decide) rfl, ?_⟩
  rintro ⟨⟨_, impossible, _⟩, _⟩
  cases impossible

theorem matching_names_not_association :
    (nameOnly unrelatedAddress).admitted = true ∧ ¬ (model nameOnly).Associated unrelatedAddress :=
  ⟨rfl, by decide⟩

theorem name_only_is_improper : ImproperReverseDNSAssociation (model nameOnly) unrelatedAddress :=
  reverseDNSAdmission_without_association_is_improper
    (observed_name_applies _ _ reverseAnswer rfl (by decide) rfl) rfl (by decide)

theorem other_request_is_improper : ImproperReverseDNSAssociation (model addressOnly) unrelatedRequest :=
  reverseDNSAdmission_without_association_is_improper
    (observed_name_applies _ _ reverseAnswer rfl (by decide) rfl) rfl (by decide)

theorem stale_snapshot_is_improper : ImproperReverseDNSAssociation (model addressOnly) stale :=
  reverseDNSAdmission_without_association_is_improper
    (observed_name_applies _ _ reverseAnswer rfl (by decide) rfl) rfl (by decide)

theorem untrusted_resolver_is_improper : ImproperReverseDNSAssociation (model addressOnly) untrusted :=
  reverseDNSAdmission_without_association_is_improper
    (observed_name_applies _ _ reverseAnswer rfl (by decide) rfl) rfl (by decide)

theorem ignored_sound_rejection_is_improper : ImproperReverseDNSAssociation (model ignoredCheck) unrelatedAddress :=
  reverseDNSAdmission_without_association_is_improper
    (observed_name_applies _ _ reverseAnswer rfl (by decide) rfl) rfl (by decide)

theorem ignored_rejection_check_still_correct : (model ignoredCheck).validation.Correct unrelatedAddress := by
  change Decision.Correct ((model ignoredCheck).Associated unrelatedAddress) (some false)
  refine ⟨false, rfl, ?_⟩
  have unsupported : ¬ (model ignoredCheck).Associated unrelatedAddress := by decide
  simp [Decision.Agrees, unsupported]

theorem valid_lookup_allowed : (repaired good).admitted = true := rfl

theorem forward_address_membership_not_first :
    (repaired { good with forward := some ⟨3, 11, 7, [99, 42], 9, 5, true⟩ }).admitted = true := rfl

theorem unrelated_address_rejected : (repaired unrelatedAddress).admitted = false := rfl

theorem unrelated_request_rejected : (repaired unrelatedRequest).admitted = false := rfl

theorem wrong_query_rejected : (repaired wrongQuery).admitted = false := rfl

theorem stale_snapshot_rejected : (repaired stale).admitted = false := rfl

theorem untrusted_resolver_rejected : (repaired untrusted).admitted = false := rfl

theorem unobserved_answer_rejected : (repaired unobserved).admitted = false := rfl

theorem absent_forward_rejected : (repaired { good with forward := none }).admitted = false := rfl

theorem empty_forward_rejected :
    (repaired { good with forward := some ⟨3, 11, 7, [], 9, 5, true⟩ }).admitted = false := rfl

theorem absent_reverse_rejected : (repaired { good with reverse := none }).admitted = false := rfl

theorem changed_reverse_address_rejected :
    (repaired { good with reverse := some ⟨3, 10, 99, 7, 9, 5, true⟩ }).admitted = false := rfl

theorem changed_forward_name_rejected :
    (repaired { good with forward := some ⟨3, 11, 99, [42], 9, 5, true⟩ }).admitted = false := rfl

theorem unpermitted_name_still_associated :
    (model repaired).Associated { good with permittedNames := [] } ∧
      (repaired { good with permittedNames := [] }).admitted = false := ⟨by decide, rfl⟩

theorem no_security_use_not_classified (run request) :
    ¬ ImproperReverseDNSAssociation { model run with usedForSecurity := fun _ _ => False } request := by
  intro weakness
  rcases weakness.1.2 with ⟨name, named, lookup, impossible⟩
  exact impossible

theorem unobserved_reverse_not_classified (run request) :
    ¬ ImproperReverseDNSAssociation { model run with reverseObserved := fun _ _ _ => False } request := by
  intro weakness
  rcases weakness.1.2 with ⟨name, named, impossible, used⟩
  exact impossible

theorem repaired_admission (request : DNSRequest) (admitted : (repaired request).admitted = true) :
    ∃ name, (repaired request).name = some name ∧ associated request name ∧ name ∈ request.permittedNames := by
  cases observed : request.reverse with
  | none => simp [repaired, observed] at admitted
  | some reply =>
      have valid : associated request reply.name ∧ reply.name ∈ request.permittedNames := by
        simpa [repaired, observed, emit] using admitted
      exact ⟨reply.name, repaired_name request reply observed, valid⟩

theorem claim_does_not_override_lookup (request : DNSRequest) (claim : Nat) :
    repaired { request with claimedName := claim } = repaired request := by
  cases request
  rfl

end CWE.AuthDNSExamples
