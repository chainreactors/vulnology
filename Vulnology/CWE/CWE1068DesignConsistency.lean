import Vulnology.Theories.ClaimObservation

namespace CWE.DesignConsistency

/-- Assertions selected from relevant design documentation. An absent or
unspecified design is not an assertion of arbitrary expected behavior. -/
structure Design (Portion Aspect Value Site : Type) where
  claims : List (ClaimObservation.Claim Portion Aspect Value Site)

end CWE.DesignConsistency

namespace CWE

def InconsistencyBetweenImplementationAndDocumentedDesign {Portion Aspect Value Site : Type}
    [DecidableEq Portion] [DecidableEq Value]
    (design : DesignConsistency.Design Portion Aspect Value Site)
    (implementation : ClaimObservation.Behavior Portion Aspect Value) : Prop :=
  ClaimObservation.Contradicted design.claims implementation

instance {Portion Aspect Value Site : Type} [DecidableEq Portion] [DecidableEq Value]
    (design : DesignConsistency.Design Portion Aspect Value Site)
    (implementation : ClaimObservation.Behavior Portion Aspect Value) :
    Decidable (InconsistencyBetweenImplementationAndDocumentedDesign design implementation) :=
  inferInstanceAs (Decidable (ClaimObservation.Contradicted design.claims implementation))

end CWE
