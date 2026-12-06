import Vulnology.CWE.CWE1120QuantitativeComplexity
import Vulnology.Theories.SourceBodyToken
import Vulnology.CWE.Halstead

namespace CWE

/-- The selected Halstead measure exceeds its approved inclusive limit. The
metric selection and classification of occurrences are explicit inputs. -/
def ExcessiveHalsteadComplexity (kind : Halstead.Measure) (tokens : List Halstead.Token)
    (maximum : Halstead.Limit kind) : Prop :=
  ExcessiveCodeComplexity (Halstead.measure kind) Halstead.Above tokens maximum

instance (kind : Halstead.Measure) (tokens : List Halstead.Token) (maximum : Halstead.Limit kind) :
    Decidable (ExcessiveHalsteadComplexity kind tokens maximum) := by
  unfold ExcessiveHalsteadComplexity
  infer_instance

end CWE
