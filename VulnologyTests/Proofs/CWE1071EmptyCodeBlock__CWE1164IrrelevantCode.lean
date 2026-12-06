import Vulnology.CWE.CWE1071EmptyCodeBlock
import Vulnology.CWE.CWE1164IrrelevantCode

namespace VulnologyTests.Proofs.CWE1071EmptyCodeBlock__CWE1164IrrelevantCode

theorem case_1071_to_1164_removal_depends_only_on_code_in_the_observed_block : (
open CWE in ∀ {F S I V : Type} (b : CallableCodeBlock F S) (m : CodeRemoval I S V),
  m.occurs b.site →
  (∀ i o, ¬ (m.original i o ↔ m.without b.site i o) →
    ∃ statements, b.containsCode = some statements ∧ true ∈ statements) →
  EmptyCodeBlock b.containsCode → IrrelevantCode m b.site
) :=
by
  intro F S I V b m present changed empty
  apply m.irrelevant_of_absent_dependency present changed
  rintro ⟨statements, observed, contains⟩
  rw [observed] at empty
  exact List.not_mem_of_count_eq_zero ((CWE.empty_code_block_iff_zero_code_statements statements).mp empty) contains

end VulnologyTests.Proofs.CWE1071EmptyCodeBlock__CWE1164IrrelevantCode
