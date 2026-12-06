import Vulnology.CWE.MccabeComplexity

namespace VulnologyTests.Proofs.MccabeComplexity

theorem case_1121_to_1120_measure : (
open CWE in ∀ {B A : Type} [DecidableEq B] [DecidableEq A] (g : ControlFlowGraph.Graph B A) (n : Nat), ExcessiveMcCabeCyclomaticComplexity g n ↔ ExcessiveCodeComplexity ControlFlowGraph.Graph.mccabe (fun a b => (b : Int) < a) g n
) :=
fun g n => Iff.rfl

end VulnologyTests.Proofs.MccabeComplexity
