import Vulnology.CWE.CWE291IpAuthentication
import Vulnology.CWE.CWE293RefererAuthentication
import Vulnology.CWE.CWE302AssumedImmutableAuthentication
import Vulnology.CWE.AuthenticationDataProtocol

namespace CWE.AuthenticationDataExamples

open AuthenticationDataProtocol

abbrev input (run : Checker) : DecisionInput AuthenticationDataProtocol.Context Field Nat where
  inScope := fun _ => True
  reached := fun _ => True
  actual := fun _ _ => 0
  feasible := fun _ _ => True
  check := run
  canSupply := fun _ _ => True

abbrev ip (run : Checker) : IPAuthentication AuthenticationDataProtocol.Context Field Nat where
  input := input run
  authenticates := fun _ => True
  isIPAddress := fun field => field = .address

abbrev referer (run : Checker) : RefererAuthentication AuthenticationDataProtocol.Context Field Nat where
  input := input run
  authenticates := fun _ => True
  checksMessageIntegrity := fun _ => False
  isReferer := fun field => field = .referer

abbrev immutable (run : Checker) : AssumedImmutableAuthentication AuthenticationDataProtocol.Context Field Nat where
  input := input run
  authenticates := fun _ => True
  assumedImmutable := fun context field => context.frozen = true ∧ field = .identity

abbrev request : AuthenticationDataProtocol.Context := ⟨7, false, true⟩

abbrev alternative (field : Field) : Values := changeOnly (fun _ => 0) field 7

theorem same_except (run context field) : (input run).SameExcept context field (alternative field) := by
  intro other different
  simp [alternative, changeOnly, different]

theorem attacker_controls (run context field) : (input run).AttackerControls context field := by
  exact ⟨alternative field, trivial, trivial, same_except run context field, by simp [alternative, changeOnly]⟩

theorem address_dependency : (input byAddress).Depends request .address :=
  ⟨alternative .address, trivial, same_except _ _ _, by decide⟩

theorem referer_dependency : (input byReferer).Depends request .referer :=
  ⟨alternative .referer, trivial, same_except _ _ _, by decide⟩

theorem identity_dependency : (input byIdentity).Depends request .identity :=
  ⟨alternative .identity, trivial, same_except _ _ _, by decide⟩

theorem ip_reliance : IPAddressAuthentication (ip byAddress) request :=
  ⟨⟨trivial, trivial, trivial⟩, trivial, .address, rfl, address_dependency⟩

theorem referer_reliance : RefererFieldAuthentication (referer byReferer) request :=
  ⟨⟨trivial, trivial, trivial⟩, Or.inl trivial, .referer, rfl, referer_dependency, attacker_controls _ _ _⟩

theorem integrity_reliance : RefererFieldAuthentication
    { referer byReferer with authenticates := fun _ => False, checksMessageIntegrity := fun _ => True } request :=
  ⟨⟨trivial, trivial, trivial⟩, Or.inr trivial, .referer, rfl, referer_dependency, attacker_controls _ _ _⟩

theorem assumed_immutable_reliance : AssumedImmutableAuthenticationData (immutable byIdentity) request :=
  ⟨⟨trivial, trivial, trivial⟩, trivial, .identity, ⟨rfl, rfl⟩, identity_dependency, attacker_controls _ _ _⟩

theorem independent_repaired (context field) : ¬ (input repaired).Depends context field :=
  independentInput_excludes_dependency (fun _ _ _ => rfl)

theorem repaired_excludes_ip (context) : ¬ IPAddressAuthentication (ip repaired) context :=
  authenticationIndependentOfIP_excludes_ipReliance (fun field _ => independent_repaired context field)

theorem repaired_excludes_referer (context) : ¬ RefererFieldAuthentication (referer repaired) context :=
  independentReferer_excludes_refererAuthentication (fun field _ => independent_repaired context field)

theorem repaired_excludes_immutable (context) : ¬ AssumedImmutableAuthenticationData (immutable repaired) context :=
  independentlyVerifiedInput_excludes_assumedImmutableAuthentication (fun field _ => independent_repaired context field)

theorem verified_accepts_any_input (values) : repaired { request with verified := true } values = some true := rfl

theorem unverified_rejects_any_input (values) : repaired request values = some false := rfl

theorem referer_without_capability_not_classified :
    ¬ RefererFieldAuthentication { referer byReferer with
      input := { input byReferer with canSupply := fun _ _ => False } } request := by
  apply immutableReferer_excludes_refererAuthentication
  intro field _
  rintro ⟨_, _, impossible, _⟩
  exact impossible

theorem control_without_dependency_not_classified :
    (input repaired).AttackerControls request .identity ∧ ¬ AssumedImmutableAuthenticationData (immutable repaired) request :=
  ⟨attacker_controls _ _ _, repaired_excludes_immutable request⟩

theorem no_immutability_assumption_not_classified :
    ¬ AssumedImmutableAuthenticationData { immutable byIdentity with assumedImmutable := fun _ _ => False } request := by
  rintro ⟨_, _, _, impossible, _⟩
  exact impossible

theorem genuinely_fixed_not_classified :
    ¬ AssumedImmutableAuthenticationData { immutable byIdentity with
      input := { input byIdentity with canSupply := fun _ alternative => alternative .identity = 0 } } request := by
  apply genuinelyImmutableInput_excludes_assumedImmutableAuthentication
  intro field trusted
  have identity : field = .identity := trusted.2
  subst field
  apply fixedInput_excludes_attackerControl
  intro alternative _ allowed
  exact allowed

theorem logging_only_not_authentication :
    ¬ IPAddressAuthentication { ip byAddress with authenticates := fun _ => False } request := by
  rintro ⟨_, impossible, _⟩
  exact impossible

theorem unreachable_not_classified :
    ¬ IPAddressAuthentication { ip byAddress with input := { input byAddress with reached := fun _ => False } } request := by
  rintro ⟨⟨_, impossible, _⟩, _⟩
  exact impossible

theorem ip_without_control_still_reliance :
    IPAddressAuthentication { ip byAddress with
      input := { input byAddress with canSupply := fun _ _ => False } } request :=
  ⟨⟨trivial, trivial, trivial⟩, trivial, .address, rfl, address_dependency⟩

theorem changing_referer_does_not_change_address_decision : ¬ (input byAddress).Depends request .referer := by
  apply independentInput_excludes_dependency
  intro alternative _ unchanged
  have address : alternative .address = 0 := unchanged .address (by decide)
  simp [byAddress, address]

theorem wrong_field_classification_not_ip :
    ¬ IPAddressAuthentication { ip byAddress with isIPAddress := fun field => field = .referer } request := by
  apply authenticationIndependentOfIP_excludes_ipReliance
  intro field marked
  subst field
  exact changing_referer_does_not_change_address_decision

theorem address_can_accept_without_verification :
    byAddress request (alternative .address) = some true ∧ repaired request (alternative .address) = some false :=
  ⟨rfl, rfl⟩

theorem referer_can_accept_without_verification :
    byReferer request (alternative .referer) = some true ∧ repaired request (alternative .referer) = some false :=
  ⟨rfl, rfl⟩

theorem mutable_identity_can_accept_without_verification :
    byIdentity request (alternative .identity) = some true ∧ repaired request (alternative .identity) = some false :=
  ⟨rfl, rfl⟩

end CWE.AuthenticationDataExamples
