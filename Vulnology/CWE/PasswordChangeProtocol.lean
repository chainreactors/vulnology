import Vulnology.CWE.PasswordSettingModel
import Vulnology.CWE.PasswordOperationProtocol

namespace CWE.PasswordChangeProtocol

open PasswordOperationProtocol

structure Request where
  context : SettingContext
  evidence : Evidence
  replacement : Option Nat
  routine : Bool
  deriving DecidableEq

abbrev Operation := Request → ChangeResult

def withAuthenticator (authenticate : SettingContext → Evidence → AuthenticationOutcome Nat) (request : Request) : ChangeResult :=
  let outcome := authenticate request.context request.evidence
  if request.routine = true then apply request.context request.replacement outcome
  else rejected request.context outcome .wrongFlow

def repaired : Operation := withAuthenticator PasswordOperationProtocol.authenticate

def unchecked : Operation := withAuthenticator fun context _ => ⟨some true, some context.identity⟩

def ignored : Operation := withAuthenticator fun context evidence =>
  let outcome := PasswordOperationProtocol.authenticate context evidence
  { outcome with established := some context.identity }

def execute (operation : Operation) (request : Request) (history : List Audit) : ChangeResult × List Audit :=
  let result := operation request
  (result, history ++ [audit request.context result])

def model (operation : Operation) : PasswordSetting Request Nat Evidence where
  authentication := {
    inScope := fun _ => True
    reached := fun _ => True
    required := fun _ => True
    claimed := fun request => some request.context.identity
    evidence := Request.evidence
    supports := fun request evidence identity => identity = request.context.identity ∧ verified request.context evidence
    check := fun request => (operation request).authentication.check }
  target := fun request => request.context.identity
  feasible := fun request => request.context.feasible = true
  changed := fun request => (operation request).Changed

theorem repaired_verified {request} (changed : (repaired request).Changed) :
    (model repaired).Verified request := by
  have established : (PasswordOperationProtocol.authenticate request.context request.evidence).established = some request.context.identity := by
    unfold repaired withAuthenticator at changed
    split at changed
    · exact apply_changed_established changed.1
    · exact (by cases changed.1)
  exact ⟨rfl, rfl, authenticate_established_verified established⟩

theorem repaired_excludes_all (request) : ¬ UnverifiedPasswordChange (model repaired) request :=
  verifiedSetting_excludes_unverifiedPasswordChange (fun changed => repaired_verified changed)

theorem repaired_changes_valid_request (request : Request) (current replacement : Nat)
    (feasible : request.context.feasible = true) (routine : request.routine = true)
    (before : request.context.current = some current) (after : request.replacement = some replacement)
    (fresh : replacement ≠ current) (supported : verified request.context request.evidence) :
    (repaired request).Changed := by
  simp [repaired, withAuthenticator, routine, apply, feasible, before, after, fresh,
    PasswordOperationProtocol.authenticate, AuthenticationOutcome.gated, supported, ChangeResult.Changed]

end CWE.PasswordChangeProtocol
