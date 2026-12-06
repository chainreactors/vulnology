import Vulnology.Theories.CheckedInput
import Vulnology.CWE.CardinalityEvidence
import Vulnology.CWE.CWE1120QuantitativeComplexity
import Vulnology.CWE.ControlFlowGraph

namespace CWE

/-- A complete control-flow graph has McCabe complexity strictly above the
inclusive maximum approved for the same scope. -/
def ExcessiveMcCabeCyclomaticComplexity {Block ArcId : Type} [DecidableEq Block] [DecidableEq ArcId]
    (graph : ControlFlowGraph.Graph Block ArcId) (approvedMaximum : Nat) : Prop :=
  ExcessiveCodeComplexity ControlFlowGraph.Graph.mccabe (fun actual limit => (limit : Int) < actual) graph approvedMaximum

instance {Block ArcId : Type} [DecidableEq Block] [DecidableEq ArcId]
    (graph : ControlFlowGraph.Graph Block ArcId) (approvedMaximum : Nat) :
    Decidable (ExcessiveMcCabeCyclomaticComplexity graph approvedMaximum) := by
  unfold ExcessiveMcCabeCyclomaticComplexity
  infer_instance

end CWE
