import Vulnology.Theories.ClaimObservation

namespace CWE

open ClaimObservation

def InaccurateSourceCodeComment {Portion Aspect Value Site : Type} [DecidableEq Portion] [DecidableEq Value]
    (comments : List (Claim Portion Aspect Value Site)) (behavior : Behavior Portion Aspect Value) : Prop :=
  ClaimObservation.Contradicted comments behavior

instance {Portion Aspect Value Site : Type} [DecidableEq Portion] [DecidableEq Value]
    (comments : List (Claim Portion Aspect Value Site)) (behavior : Behavior Portion Aspect Value) :
    Decidable (InaccurateSourceCodeComment comments behavior) := by
  unfold InaccurateSourceCodeComment
  infer_instance

end CWE
