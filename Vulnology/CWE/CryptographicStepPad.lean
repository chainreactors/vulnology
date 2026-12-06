import Vulnology.CWE.CryptographicSteps

namespace CWE.CryptographicSteps.TwoBitPad

def alphabet := [0, 1, 2, 3]

private def masked (positions : List Nat) (message key : Nat) :=
  let low := if positions.contains 0 then key &&& 1 else 0
  let high := if positions.contains 1 then key &&& 2 else 0
  message ^^^ low ^^^ high

private def outputs (positions : List Nat) (message : Nat) := alphabet.map (masked positions message)

def table (positions : List Nat) := alphabet.map (outputs positions)

/-- Each column corresponds to one of four equally probable fresh pads. All
messages in the reviewed domain must yield the same mass for each ciphertext. -/
def independent (messages positions : List Nat) := messages.all fun left => messages.all fun right =>
  alphabet.all fun c => (outputs positions left).count c == (outputs positions right).count c

structure Configuration where
  positions : List Nat
  messages : List Nat
  promised : Bool

def Configuration.model (e : Configuration) : CryptographicSteps Nat Unit where
  required := [0,1]
  implemented := e.positions
  advertised := if e.promised then [()] else []
  provides restored _ := independent e.messages (e.positions ++ restored) = true

instance (e : Configuration) : Decidable (MissingCryptographicStep e.model) := by
  unfold MissingCryptographicStep CryptographicSteps.loss Configuration.model
  infer_instance

end CWE.CryptographicSteps.TwoBitPad
