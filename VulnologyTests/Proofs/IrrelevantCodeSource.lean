import Vulnology.CWE.IrrelevantCodeSource

namespace VulnologyTests.Proofs.IrrelevantCodeSource

theorem case_561_to_1164_reparsed_removal : (
open CWE CWE.IrrelevantCode.Source in ∀ {Value Event : Type} {before after : Inventory} {span : SourceEdit.Span},
  before.certifies after span → ∀ effects : (Nat × Value) → Event → (Nat × Value) → Prop,
  DeadCode before.controlFlow.execution span.start_byte ∧ IrrelevantCode (before.removal after span.start_byte effects) span.start_byte
) :=
open CWE in fun checked effects => ⟨StatementReachability.Source.Inventory.deadCode checked.2.1, IrrelevantCode.Source.Inventory.removal_preserves checked effects⟩

end VulnologyTests.Proofs.IrrelevantCodeSource
