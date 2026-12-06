import VulnologyExamples.IrrelevantCodeExamples

namespace VulnologyTests.Proofs.IrrelevantCodeExamples

theorem case_1164_all_effects_and_behaviors_preserved : (
∀ (Value Event : Type) (effects : (Nat × Value) → Event → (Nat × Value) → Prop), CWE.IrrelevantCode (CWE.IrrelevantCode.Examples.before.removal CWE.IrrelevantCode.Examples.after CWE.IrrelevantCode.Examples.span.start_byte effects) CWE.IrrelevantCode.Examples.span.start_byte
) :=
by intro Value Event effects; exact CWE.IrrelevantCode.Examples.all_effects_preserved effects

theorem case_1164_no_op_removal : (
CWE.IrrelevantCode (CWE.IrrelevantCode.Examples.commands [none, some 7]) 0
) :=
CWE.IrrelevantCode.Examples.no_op_is_irrelevant

theorem case_1164_audit_removal_is_not_irrelevant : (
¬ CWE.IrrelevantCode (CWE.IrrelevantCode.Examples.commands [some 7]) 0
) :=
CWE.IrrelevantCode.Examples.audit_is_relevant

theorem case_1164_absent_code_is_not_irrelevant : (
¬ CWE.IrrelevantCode (CWE.IrrelevantCode.Examples.commands []) 0
) :=
by intro absent; exact (Nat.not_lt_zero 0) absent.1

theorem case_1164_infinite_executions_are_preserved : (
TransitionSystem.Produces CWE.IrrelevantCode.Examples.spinning () (.infinite (fun _ => ()) (fun _ => ())) ∧ ¬ TransitionSystem.Produces CWE.IrrelevantCode.Examples.halted () (.infinite (fun _ => ()) (fun _ => ()))
) :=
CWE.IrrelevantCode.Examples.divergence_is_observable

theorem case_1164_stopping_is_not_an_empty_prefix : (
TransitionSystem.Produces CWE.IrrelevantCode.Examples.halted () (.stopped [] ()) ∧ ¬ TransitionSystem.Produces CWE.IrrelevantCode.Examples.spinning () (.stopped [] ())
) :=
CWE.IrrelevantCode.Examples.stopping_is_observable

theorem case_1164_reuses_dead_code_certificate : (
CWE.DeadCode CWE.IrrelevantCode.Examples.before.controlFlow.execution 4
) :=
by exact CWE.StatementReachability.Source.Inventory.deadCode (by decide)

theorem case_1164_reject_live : (
¬ CWE.IrrelevantCode.Examples.live.certifies CWE.IrrelevantCode.Examples.after (CWE.IrrelevantCode.Examples.span)
) :=
by decide

theorem case_1164_reject_unchanged : (
¬ CWE.IrrelevantCode.Examples.before.certifies CWE.IrrelevantCode.Examples.before (CWE.IrrelevantCode.Examples.span)
) :=
by decide

theorem case_1164_reject_denial : (
¬ CWE.IrrelevantCode.Examples.before.certifies CWE.IrrelevantCode.Examples.denial (CWE.IrrelevantCode.Examples.span)
) :=
by decide

theorem case_1164_reject_extra_branch : (
¬ CWE.IrrelevantCode.Examples.before.certifies CWE.IrrelevantCode.Examples.extraBranch (CWE.IrrelevantCode.Examples.span)
) :=
by decide

theorem case_1164_reject_binding_change : (
¬ CWE.IrrelevantCode.Examples.before.certifies CWE.IrrelevantCode.Examples.changedBinding (CWE.IrrelevantCode.Examples.span)
) :=
by decide

theorem case_1164_reject_unknown_span : (
¬ CWE.IrrelevantCode.Examples.before.certifies CWE.IrrelevantCode.Examples.after (⟨4, 8⟩)
) :=
by decide

theorem case_1164_blanking_preserves_newlines_and_utf8_offsets : (
CWE.SourceEdit.Span.blanks ⟨3, 8⟩ "é a
+ 1;" "é  
   ;" ∧ CWE.SourceEdit.blank "é\r\n" = "  \r\n"
) :=
by
  constructor
  · exact ⟨⟨"é ", "a\n+ 1", ";"⟩, by decide⟩
  · decide

end VulnologyTests.Proofs.IrrelevantCodeExamples
