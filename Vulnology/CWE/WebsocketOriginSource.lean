import Vulnology.CWE.WebsocketOrigin
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.BrowserOriginHeader

namespace CWE.WebSocketOrigin

inductive Error where | unknownSourcePolicy
  deriving DecidableEq

/-- The reviewer independently binds validity to the source of this receipt.
A successful comparison of a header value alone cannot attest its origin. -/
def assess (usesSocket : Bool) (checked : Option Bool) (validSource : Option Bool) : Except Error Bool :=
  (CheckedInput.require .unknownSourcePolicy validSource).map fun valid => usesSocket && checked != some valid

theorem assess_iff (usesSocket valid : Bool) (checked : Option Bool) :
    assess usesSocket checked (some valid) = .ok true ↔
      MissingOriginValidationInWebSockets (observation usesSocket valid checked) () := by
  rw [observation_iff]
  simp [assess, CheckedInput.require, Except.map]

end CWE.WebSocketOrigin
