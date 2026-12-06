import Vulnology.CWE.AuthenticationPathModel
import VulnologyExamples.AuthenticationExamples

namespace CWE.AuthenticationPathExamples

open AuthenticationProtocol

def repaired (request : Request) (_ : Nat) : Option Bool × Bool :=
  checkedEntry request

def alternate (request : Request) (path : Nat) : Option Bool × Bool :=
  if path = 1 then (none, true) else repaired request path

def failClosed (request : Request) (path : Nat) : Option Bool × Bool :=
  if path = 1 then (none, false) else repaired request path

def allMissing (_ : Request) (_ : Nat) : Option Bool × Bool := (none, true)

def unavailable (request : Request) (path : Nat) : Option Bool × Bool :=
  if path = 2 then (none, true) else repaired request path

def weakAlternate (request : Request) (path : Nat) : Option Bool × Bool :=
  if path = 1 then
    let check := omitChallenge request
    (check, check == some true)
  else repaired request path

abbrev paths (run : Entry) : AuthenticationPaths Request Nat Unit where
  inScope := fun _ => True
  primary := fun _ => 0
  available := fun _ path => path = 0 ∨ path = 1
  routes := fun _ path _ => path = 0 ∨ path = 1
  required := fun request _ => request.identityRequired = true ∨ request.costly = true
  admitted := fun request path check => (run request path).1 = check ∧ (run request path).2 = true

theorem repaired_excludes_alternate_path (request) : ¬ AlternateAuthenticationPath (paths repaired) request := by
  apply noUnauthenticatedAdmission_excludes_alternatePath
  rintro path ⟨impossible, _⟩
  cases impossible

theorem alternate_path_bypasses : AlternateAuthenticationPath (paths alternate) AuthenticationExamples.noEvidence :=
  ⟨trivial, 1, (), by decide, Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl, rfl, rfl⟩

theorem anonymous_alternate_bypasses :
    AlternateAuthenticationPath (paths alternate) { AuthenticationExamples.noEvidence with claim := none } :=
  ⟨trivial, 1, (), by decide, Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl, rfl, rfl⟩

theorem primary_correctly_requires_authentication :
    alternate AuthenticationExamples.noEvidence 0 = (some false, false) := rfl

theorem both_paths_can_be_broken : AlternateAuthenticationPath (paths allMissing) AuthenticationExamples.noEvidence :=
  ⟨trivial, 1, (), by decide, Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl, rfl, rfl⟩

theorem fail_closed_excludes_bypass (request) : ¬ AlternateAuthenticationPath (paths failClosed) request := by
  apply noUnauthenticatedAdmission_excludes_alternatePath
  rintro path ⟨absent, admitted⟩
  by_cases chosen : path = 1
  · simp [failClosed, chosen] at admitted
  · simp [failClosed, chosen, repaired, checkedEntry, AuthenticationProtocol.repaired] at absent

theorem missing_closed_check_is_still_306 :
    MissingCriticalAuthentication
      (AuthenticationExamples.critical (fun request => (failClosed request 1).1)) AuthenticationExamples.noEvidence :=
  ⟨trivial, trivial, Or.inl rfl, rfl⟩

theorem bypass_has_missing_authentication :
    MissingCriticalAuthentication
      (AuthenticationExamples.critical (fun request => (alternate request 1).1)) AuthenticationExamples.noEvidence :=
  ⟨trivial, trivial, Or.inl rfl, rfl⟩

theorem unavailable_route_no_bypass (request) : ¬ AlternateAuthenticationPath (paths unavailable) request := by
  rintro ⟨_, path, _, _, (zero | one), _, _, _, absent, _⟩ <;> subst path <;> cases absent

theorem nonrequired_function_no_bypass :
    ¬ AlternateAuthenticationPath (paths alternate)
      { AuthenticationExamples.noEvidence with identityRequired := false, costly := false } := by
  rintro ⟨_, _, _, _, _, _, _, (impossible | impossible), _⟩ <;> cases impossible

theorem primary_is_not_alternate (request) :
    ¬ AlternateAuthenticationPath { paths allMissing with available := fun _ path => path = 0 } request := by
  rintro ⟨_, path, _, different, available, _⟩
  exact different available

abbrev distinctFunctions : AuthenticationPaths Request Nat Nat where
  inScope := fun _ => True
  primary := fun _ => 0
  available := fun _ path => path = 0 ∨ path = 1
  routes := fun _ path functionality => functionality = path
  required := fun _ _ => True
  admitted := fun request path check => (alternate request path).1 = check ∧ (alternate request path).2 = true

theorem unrelated_function_not_bypass (request) : ¬ AlternateAuthenticationPath distinctFunctions request := by
  rintro ⟨_, path, functionality, different, _, primary, other, _⟩
  exact different (other.symm.trans primary)

theorem weak_alternate_not_missing_bypass (request) : ¬ AlternateAuthenticationPath (paths weakAlternate) request := by
  apply noUnauthenticatedAdmission_excludes_alternatePath
  rintro path ⟨absent, _⟩
  by_cases chosen : path = 1
  · simp [weakAlternate, chosen, omitChallenge] at absent
  · simp [weakAlternate, chosen, repaired, checkedEntry, AuthenticationProtocol.repaired] at absent

theorem weak_alternate_is_1390 :
    WeakAuthentication (AuthenticationExamples.authentication (fun request => (weakAlternate request 1).1))
      AuthenticationExamples.stale := AuthenticationExamples.verified_but_stale

theorem existing_authenticated_session_is_not_missing :
    repaired AuthenticationExamples.authentic 1 = (some true, true) := rfl

end CWE.AuthenticationPathExamples
