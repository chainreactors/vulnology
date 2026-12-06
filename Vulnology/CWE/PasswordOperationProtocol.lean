import Vulnology.CWE.AuthenticationProtocol
import Vulnology.CWE.AuthenticationOutcome

/-! Shared password-setting boundary. Password values are symbolic fixture
values, not production password storage. Audit records contain no old/new
password, security answer, credential or outgoing secret. Verifier and trust
contexts are approved host inputs, not caller-controlled authentication flags. -/
namespace CWE.PasswordOperationProtocol

open AuthenticationProtocol

structure SettingContext where
  identity : Nat
  actor : Nat
  issuer : Nat
  challenge : Nat
  current : Option Nat
  feasible : Bool
  authorized : Bool
  deriving DecidableEq

structure Evidence where
  original : Option Nat
  alternate : Option Credential
  deriving DecidableEq

def alternateRequest (context : SettingContext) (evidence : Evidence) : AuthenticationProtocol.Request :=
  ⟨some context.identity, context.issuer, context.challenge, evidence.alternate, true, false⟩

def originalValid (context : SettingContext) (evidence : Evidence) : Prop :=
  context.current.isSome = true ∧ evidence.original = context.current

instance (context : SettingContext) (evidence : Evidence) : Decidable (originalValid context evidence) :=
  inferInstanceAs (Decidable (_ ∧ _))

def alternateValid (context : SettingContext) (evidence : Evidence) : Prop :=
  AuthenticationProtocol.valid (alternateRequest context evidence)

instance (context : SettingContext) (evidence : Evidence) : Decidable (alternateValid context evidence) :=
  inferInstanceAs (Decidable (AuthenticationProtocol.valid _))

def verified (context : SettingContext) (evidence : Evidence) : Prop :=
  originalValid context evidence ∨ alternateValid context evidence

instance (context : SettingContext) (evidence : Evidence) : Decidable (verified context evidence) :=
  inferInstanceAs (Decidable (_ ∨ _))

def authenticate (context : SettingContext) (evidence : Evidence) : AuthenticationOutcome Nat :=
  AuthenticationOutcome.gated (some context.identity) (some (decide (verified context evidence)))

def alternate (context : SettingContext) (evidence : Evidence) : AuthenticationOutcome Nat :=
  AuthenticationOutcome.gated (some context.identity) (AuthenticationProtocol.repaired (alternateRequest context evidence))

inductive Failure where
  | wrongFlow | unreachable | missingCurrent | missingReplacement | notFresh
  | missingVerifier | authenticationRejected | missingQuestion | missingRecipient
  | missingLimit | invalidLimit | clockRegression | rateBlocked
  deriving DecidableEq

inductive Verdict where
  | changed | unchanged | error (reason : Failure)
  deriving DecidableEq

structure ChangeResult where
  authentication : AuthenticationOutcome Nat
  before : Option Nat
  after : Option Nat
  verdict : Verdict
  deriving DecidableEq

def rejected (context : SettingContext) (authentication : AuthenticationOutcome Nat) (reason : Failure) : ChangeResult :=
  ⟨authentication, context.current, context.current, .error reason⟩

def apply (context : SettingContext) (replacement : Option Nat) (authentication : AuthenticationOutcome Nat) : ChangeResult :=
  if context.feasible = false then rejected context authentication .unreachable
  else match context.current with
    | none => rejected context authentication .missingCurrent
    | some current => match replacement with
      | none => rejected context authentication .missingReplacement
      | some password =>
        if password = current then rejected context authentication .notFresh
        else if authentication.check = none then rejected context authentication .missingVerifier
        else if authentication.established = some context.identity then
          ⟨authentication, context.current, some password, .changed⟩
        else rejected context authentication .authenticationRejected

def ChangeResult.Changed (result : ChangeResult) : Prop :=
  result.verdict = .changed ∧ result.after ≠ result.before

instance (result : ChangeResult) : Decidable result.Changed := inferInstanceAs (Decidable (_ ∧ _))

structure Audit where
  identity : Nat
  actor : Nat
  check : Option Bool
  established : Option Nat
  verdict : Verdict
  deriving DecidableEq

def audit (context : SettingContext) (result : ChangeResult) : Audit :=
  ⟨context.identity, context.actor, result.authentication.check, result.authentication.established, result.verdict⟩

theorem apply_changed_established {context replacement authentication}
    (changed : (apply context replacement authentication).verdict = .changed) :
    authentication.established = some context.identity := by
  unfold apply at changed
  split at changed
  · contradiction
  · split at changed
    · contradiction
    · split at changed
      · contradiction
      · split at changed
        · contradiction
        · split at changed
          · contradiction
          · split at changed
            · assumption
            · contradiction

theorem authenticate_established_verified {context evidence}
    (established : (authenticate context evidence).established = some context.identity) : verified context evidence := by
  have check := AuthenticationOutcome.gated_enforces _ _ _ established
  have accepted : decide (verified context evidence) = true := Option.some.inj check
  exact of_decide_eq_true accepted

theorem alternate_established_valid {context evidence}
    (established : (alternate context evidence).established = some context.identity) : alternateValid context evidence := by
  have check := AuthenticationOutcome.gated_enforces _ _ _ established
  exact of_decide_eq_true (Option.some.inj check)

theorem apply_before (context replacement authentication) :
    (apply context replacement authentication).before = context.current := by
  unfold apply
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split <;> rfl

end CWE.PasswordOperationProtocol
