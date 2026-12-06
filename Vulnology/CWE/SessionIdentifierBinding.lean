import Vulnology.CWE.SessionModel

/-! Bearer identifiers and logical session handles are distinct objects.
Authority includes the issuer AND the acceptance scope. Capabilities and
causal origins are independently approved facts, not inferred from a token's
syntax, predictability, an asserted cookie change or an audit verdict. -/
namespace CWE

inductive SessionIdentifierRole where
  | preauthentication | association | authentication | protectedUse
  deriving DecidableEq

structure SessionIdentifierBinding (Occurrence Session Identity Evidence Actor Moment Identifier Authority : Type) where
  lifecycle : SessionLifecycle Occurrence Session Identity Evidence Actor Moment
  inScope : Occurrence → Prop
  actual : Occurrence → Prop
  role : Occurrence → SessionIdentifierRole
  identifier : Occurrence → Option Identifier
  authority : Occurrence → Authority
  actor : Occurrence → Actor
  source : Occurrence → Option Occurrence
  known : Occurrence → Actor → Identifier → Prop
  canAssociate : Occurrence → Actor → Actor → Identifier → Prop
  canPresent : Occurrence → Actor → Identifier → Prop
  bound : Occurrence → Identifier → Session → Prop
  resolved : Occurrence → Option Session
  protectedEffect : Occurrence → Session → Identity → Prop

end CWE
