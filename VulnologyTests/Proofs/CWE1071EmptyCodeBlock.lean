import Vulnology.CWE.CWE1071EmptyCodeBlock

namespace VulnologyTests.Proofs.CWE1071EmptyCodeBlock

theorem case_1071_empty_statement_sequence : (
CWE.EmptyCodeBlock (some [])
) :=
by decide

theorem case_1071_empty_statement_nodes_do_not_add_code : (
CWE.EmptyCodeBlock (some [false, false])
) :=
by decide

theorem case_1071_presence_of_a_statement_even_if_unreachable : (
¬ CWE.EmptyCodeBlock (some [true])
) :=
by decide

theorem case_1071_unresolved_block_is_not_empty : (
¬ CWE.EmptyCodeBlock none
) :=
by decide

theorem case_1071_body_count_equivalence : (
∀ statements, CWE.EmptyCodeBlock (some statements) ↔ CWE.EmptyCodeBlockFromCount (statements.count true)
) :=
CWE.empty_code_block_iff_zero_code_statements

end VulnologyTests.Proofs.CWE1071EmptyCodeBlock
