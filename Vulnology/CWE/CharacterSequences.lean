import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken

/-! Character sequences carry actual interpreted effects, not only role labels.
The same parser assessment supplies decoded data, meta/control state transitions
or malformed-sequence rejection, with a valid output span and local obligation.
An applied control operation need not change state (it can be a no-op there). -/
namespace CWE

inductive SequenceRole where
  | escape | meta | control
  deriving DecidableEq

inductive SequenceEffect (Token : Type u) (State : Type v) where
  | escape (decoded : List Token)
  | meta (before after : State)
  | control (before after : State)
  | malformed (role : SequenceRole)
  deriving DecidableEq

def SequenceEffect.role {Token : Type u} {State : Type v} : SequenceEffect Token State → SequenceRole
  | .escape _ => .escape
  | .meta _ _ => .meta
  | .control _ _ => .control
  | .malformed role => role

abbrev SequenceUse (Token : Type u) (State : Type v) := SyntaxUse Token (SequenceEffect Token State)
abbrev SequenceObservation (Token : Type u) (State : Type v) := SyntaxObservation Token (SequenceEffect Token State)

abbrev CharacterSequences (Input : Type u) (Wire : Type v) (Meaning : Type w)
    (Token : Type x) (State : Type y) := InterpretedSyntax Input Wire Meaning Token (SequenceEffect Token State)

end CWE
