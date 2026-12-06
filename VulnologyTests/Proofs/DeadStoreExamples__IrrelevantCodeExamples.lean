import VulnologyExamples.DeadStoreExamples
import VulnologyExamples.IrrelevantCodeExamples

namespace VulnologyTests.Proofs.DeadStoreExamples__IrrelevantCodeExamples

theorem case_563_unused_write_still_emits_its_statement_in_the_audit : (
open CWE CWE.DeadStore.Examples CWE.IrrelevantCode.Examples in
  let audit := commands (replaced.statements.map (fun row => some row.site))
  ∃ row, replaced.statements[0]? = some row ∧ AssignmentWithoutUse replaced.execution row.site 2 ∧ ¬ IrrelevantCode audit 0
) :=
open CWE CWE.DeadStore.Examples in by
  refine ⟨_, rfl, DeadStore.Source.Inventory.deadStore (certificate := first) (by decide), ?_⟩
  intro erased
  have lost := (erased.2 () [2,4,6]).mp rfl
  cases lost

end VulnologyTests.Proofs.DeadStoreExamples__IrrelevantCodeExamples
