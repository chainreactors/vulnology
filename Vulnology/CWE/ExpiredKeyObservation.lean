import Vulnology.CWE.CredentialUse
import Vulnology.CWE.CredentialExpirationInput
import Vulnology.CWE.CWE672OperationAfterRelease
import Vulnology.CWE.CWE324ExpiredKeyUse

namespace CWE.ExpiredKeyUse

open CredentialExpirationInput (ExpirationContext Key)

/-- A completed observation and its independently identified validity record.
Source inspection must establish occurrence, key identity and time before
constructing this value. A known, unconsumed key can be represented directly. -/
structure Observation where
  occurrence : Nat
  selected : Key
  kind : CredentialKind
  consumed : Bool
  validFor : Key
  validity : ExpirationContext

def Observation.use (o : Observation) : CredentialUse Nat Unit Key where
  inScope site := site = o.occurrence
  reached site := site = o.occurrence
  deployment _ := ()
  credential _ := some o.selected
  kind _ := o.kind
  purpose _ := .cryptographicOperation
  uses site key := site = o.occurrence ∧ key = o.selected ∧ o.consumed = true
  potentiallyCritical _ := False

def Observation.context (o : Observation) (site : Nat) (key : Key) : Option ExpirationContext :=
  if site = o.occurrence ∧ key = o.validFor then some o.validity else none

def Observation.violated (o : Observation) : Bool :=
  decide (o.consumed = true ∧ o.kind = .cryptographicKey ∧ o.selected = o.validFor ∧ o.validity.Expired)

theorem Observation.violated_iff (o : Observation) :
    o.violated = true ↔ UseOfKeyPastExpiration o.use o.context o.occurrence o.selected := by
  by_cases same : o.selected = o.validFor <;>
    simp [violated, UseOfKeyPastExpiration, CredentialUse.Used, use, context, same]

end CWE.ExpiredKeyUse
