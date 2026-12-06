/-! Sufficient factor combinations of the authentication algorithm actually
used in one approved security context. A basis is sufficient for the mechanism,
not merely a set of credentials attached to one successful request. Factor
classes are assigned by the approved verifier/model, never by claimant labels;
repeated secrets or checks of the same class remain one factor. -/
namespace CWE

structure AuthenticationFactors (Context : Type u) (Factor : Type v) (Kind : Type w) where
  inScope : Context → Prop
  algorithmUsed : Context → Prop
  multipleRequired : Context → Prop
  sufficient : Context → List Factor → Prop
  kind : Context → Factor → Kind

end CWE
