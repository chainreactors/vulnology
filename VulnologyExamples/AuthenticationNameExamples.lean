import Vulnology.CWE.AuthenticationNameModel
import VulnologyExamples.AuthenticationExamples

namespace CWE.AuthenticationNameExamples

open AuthenticationProtocol

def canonical (name : Nat) : Nat := name % 2

def repaired (request : Request) (name : Nat) : Option Bool × Bool :=
  if canonical name = 0 then checkedEntry request else (none, true)

def rawNameOnly (request : Request) (name : Nat) : Option Bool × Bool :=
  if name = 0 then checkedEntry request else (none, true)

def rejectAll (_ : Request) (_ : Nat) : Option Bool × Bool := (some false, false)

def noChecks (_ : Request) (_ : Nat) : Option Bool × Bool := (none, true)

abbrev authentication (run : Entry) : Authentication (Request × Nat) Nat (Option Credential) where
  inScope := fun _ => True
  reached := fun _ => True
  required := fun call => canonical call.2 = 0 ∧ (call.1.identityRequired = true ∨ call.1.costly = true)
  claimed := fun call => call.1.claim
  evidence := fun call => call.1.credential
  supports := fun call => supports call.1
  check := fun call => (run call.1 call.2).1

abbrev names (run : Entry) : AuthenticationNames Request Nat Nat Nat (Option Credential) where
  authentication := authentication run
  resolves := fun _ name target => canonical name = target
  available := fun _ _ => True
  nameBased := fun request => ∃ first second, (run request first).1 ≠ (run request second).1

theorem repaired_sufficient (request name) (required : (authentication repaired).SiteApplies (request, name)) :
    (authentication repaired).CheckSufficient (request, name) := by
  change Decision.Sound (valid request) ((repaired request name).1)
  rw [repaired, if_pos required.2.2.1]
  exact AuthenticationExamples.repaired_sufficient request

theorem repaired_excludes_name_failure (request) : ¬ ImproperAlternateNameAuthentication (names repaired) request :=
  sufficientNameAuthentication_excludes_alternateNameFailure (repaired_sufficient request)

theorem raw_name_based (request) : (names rawNameOnly).nameBased request := by
  refine ⟨0, 1, ?_⟩
  intro impossible
  cases impossible

theorem alias_missing_authentication :
    ImproperAlternateNameAuthentication (names rawNameOnly) AuthenticationExamples.noEvidence := by
  refine ⟨raw_name_based _, 0, 2, 0, by decide, rfl, rfl, trivial,
    ⟨trivial, trivial, rfl, Or.inl rfl⟩, ?_⟩
  rintro ⟨decision, impossible, _⟩
  cases impossible

theorem anonymous_alias_missing_authentication :
    ImproperAlternateNameAuthentication (names rawNameOnly)
      { AuthenticationExamples.noEvidence with claim := none } := by
  refine ⟨raw_name_based _, 0, 2, 0, by decide, rfl, rfl, trivial,
    ⟨trivial, trivial, rfl, Or.inl rfl⟩, ?_⟩
  rintro ⟨decision, impossible, _⟩
  cases impossible

theorem alias_entry_is_feasible : rawNameOnly AuthenticationExamples.noEvidence 2 = (none, true) := rfl

theorem primary_rejects_missing_evidence : rawNameOnly AuthenticationExamples.noEvidence 0 = (some false, false) := rfl

theorem arbitrary_aliases (request first second) (same : canonical first = canonical second) :
    repaired request first = repaired request second := by simp only [repaired, same]

theorem public_name_may_skip_check (request) : repaired request 1 = (none, true) := rfl

theorem valid_alias_accepted : repaired AuthenticationExamples.authentic 2 = (some true, true) := rfl

theorem alias_with_missing_evidence_rejected :
    repaired AuthenticationExamples.noEvidence 2 = (some false, false) := rfl

theorem no_alias_relation_no_289 (run request) :
    ¬ ImproperAlternateNameAuthentication { names run with resolves := fun _ name target => name = target } request := by
  rintro ⟨_, original, alternate, _, distinct, originalTarget, alternateTarget, _⟩
  exact distinct (originalTarget.trans alternateTarget.symm)

theorem unavailable_alias_no_289 (run request) :
    ¬ ImproperAlternateNameAuthentication { names run with available := fun _ _ => False } request := by
  rintro ⟨_, _, _, _, _, _, _, impossible, _⟩
  exact impossible

theorem non_name_based_missing_not_289 (request) : ¬ ImproperAlternateNameAuthentication (names noChecks) request := by
  rintro ⟨⟨_, _, impossible⟩, _⟩
  exact impossible rfl

theorem rejecting_aliases_not_bypass (request) : ¬ ImproperAlternateNameAuthentication (names rejectAll) request := by
  apply sufficientNameAuthentication_excludes_alternateNameFailure
  intro _ _
  exact Decision.rejected_is_sound _

theorem public_target_not_289 :
    ¬ ImproperAlternateNameAuthentication (names rawNameOnly)
      { AuthenticationExamples.noEvidence with identityRequired := false, costly := false } := by
  rintro ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, impossible | impossible⟩, _⟩ <;> cases impossible

end CWE.AuthenticationNameExamples
