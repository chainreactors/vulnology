/-! Protocol event roles and protected proof directions are separate concepts.
Direction belongs to the keyed computation, not an unprotected message label. -/
namespace CWE

inductive ReflectionRole where
  | serverChallenge
  | peerChallenge
  | serverProof
  | peerProof
  deriving DecidableEq

inductive ReflectionDirection where
  | server
  | peer
  deriving DecidableEq

end CWE
