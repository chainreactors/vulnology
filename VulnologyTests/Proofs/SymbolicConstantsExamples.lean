import VulnologyExamples.SymbolicConstantsExamples

namespace VulnologyTests.Proofs.SymbolicConstantsExamples

theorem case_1106_evolving_literal : (
CWE.InsufficientUseOfSymbolicConstants [CWE.SymbolicConstants.Examples.inlineValue] (CWE.SymbolicConstants.Examples.evolving)
) :=
by decide

theorem case_1106_symbolic_reference : (
¬ CWE.InsufficientUseOfSymbolicConstants [CWE.SymbolicConstants.Examples.namedValue] (CWE.SymbolicConstants.Examples.evolving)
) :=
by decide

theorem case_1106_stable_literal : (
¬ CWE.InsufficientUseOfSymbolicConstants [CWE.SymbolicConstants.Examples.inlineValue] (fun _ => False)
) :=
by decide

theorem case_1106_another_sites_requirement : (
¬ CWE.InsufficientUseOfSymbolicConstants [CWE.SymbolicConstants.Examples.unrelated] (CWE.SymbolicConstants.Examples.evolving)
) :=
by decide

theorem case_1106_same_value_is_not_same_notation : (
¬ CWE.InsufficientUseOfSymbolicConstants [CWE.SymbolicConstants.Examples.namedValue, CWE.SymbolicConstants.Examples.unrelated] (CWE.SymbolicConstants.Examples.evolving)
) :=
by decide

theorem case_1106_mixed_evolving_use : (
CWE.InsufficientUseOfSymbolicConstants [CWE.SymbolicConstants.Examples.namedValue, CWE.SymbolicConstants.Examples.inlineValue] (CWE.SymbolicConstants.Examples.evolving)
) :=
by decide

theorem case_1106_empty_use_inventory : (
¬ CWE.InsufficientUseOfSymbolicConstants ([] : List (CWE.LiteralConstants.Use Nat String String)) (CWE.SymbolicConstants.Examples.evolving)
) :=
by decide

end VulnologyTests.Proofs.SymbolicConstantsExamples
