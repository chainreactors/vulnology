/-! Failed authentication occurrences in an approved short sliding window.
Each list position denotes a distinct actual attempt, not another copy of an
observation. Key attribution, time, completeness and short-window policy must
come from the approved execution context. -/
namespace CWE

inductive AuthenticationAttemptError where
  | invalidPolicy
  | clockRegression
  | missingVerifier
  deriving DecidableEq

inductive AuthenticationAttemptVerdict where
  | blocked
  | succeeded
  | failed
  | error (reason : AuthenticationAttemptError)
  deriving DecidableEq

structure AuthenticationAttemptEvent (Key : Type u) where
  key : Key
  moment : Nat
  verdict : AuthenticationAttemptVerdict
  deriving DecidableEq

structure AuthenticationAttemptWindow (Key : Type u) where
  key : Key
  moment : Nat
  width : Nat
  budget : Nat
  deriving DecidableEq

abbrev AuthenticationAttemptWindow.Contains [DecidableEq Key]
    (window : AuthenticationAttemptWindow Key) (event : AuthenticationAttemptEvent Key) : Prop :=
  event.key = window.key ∧ event.verdict = .failed ∧ event.moment ≤ window.moment ∧ window.moment < event.moment + window.width

instance [DecidableEq Key] (window : AuthenticationAttemptWindow Key) (event : AuthenticationAttemptEvent Key) :
    Decidable (window.Contains event) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def AuthenticationAttemptWindow.failedCount [DecidableEq Key]
    (window : AuthenticationAttemptWindow Key) (events : List (AuthenticationAttemptEvent Key)) : Nat :=
  events.countP fun event => decide (window.Contains event)

structure AuthenticationAttemptRestriction (Key : Type u) where
  events : List (AuthenticationAttemptEvent Key)
  inScope : AuthenticationAttemptWindow Key → Prop
  required : AuthenticationAttemptWindow Key → Prop
  short : AuthenticationAttemptWindow Key → Prop
  feasible : AuthenticationAttemptWindow Key → Prop

end CWE
