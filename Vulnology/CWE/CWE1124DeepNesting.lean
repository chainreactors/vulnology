import Vulnology.Theories.CheckedInput
import Vulnology.CWE.CWE1120QuantitativeComplexity
import Vulnology.CWE.LexicalNesting

namespace CWE

/-- Some lexical region within one code scope is nested more deeply than the
independently approved maximum. An invalid inventory has no measured depth. -/
def ExcessivelyDeepNesting {Site : Type} [DecidableEq Site]
    (regions : List (LexicalNesting.Region Site)) (approvedMaximum : Nat) : Prop :=
  ExcessiveCodeComplexity LexicalNesting.maximumDepth (fun actual limit => limit < actual) regions approvedMaximum

instance {Site : Type} [DecidableEq Site] (regions : List (LexicalNesting.Region Site)) (approvedMaximum : Nat) :
    Decidable (ExcessivelyDeepNesting regions approvedMaximum) := by
  unfold ExcessivelyDeepNesting
  infer_instance

end CWE
