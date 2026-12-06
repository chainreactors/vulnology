import Vulnology.Mod.LexicalNesting

namespace VulnologyTests.Proofs.LexicalNesting

theorem case_1124_to_1120_measure : (
open CWE in ∀ {S : Type} [DecidableEq S] (xs : List (LexicalNesting.Region S)) (n : Nat), ExcessivelyDeepNesting xs n ↔ ExcessiveCodeComplexity LexicalNesting.maximumDepth (fun a b => b < a) xs n
) :=
fun xs n => Iff.rfl

end VulnologyTests.Proofs.LexicalNesting
