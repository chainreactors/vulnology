import VulnologyExamples.StatementReachabilityExamples

namespace VulnologyTests.Proofs.StatementReachabilityExamples

theorem case_561_disconnected_statement_is_dead : (
CWE.DeadCode CWE.StatementReachability.Examples.complete.execution 3
) :=
by exact CWE.StatementReachability.Examples.complete.deadCode (site := 3) (by decide)

theorem case_561_nonexistent_statement_is_not_dead : (
¬ CWE.DeadCode CWE.StatementReachability.Examples.complete.execution 6
) :=
by intro dead; exact (by decide : ¬ (6 ∈ CWE.StatementReachability.Examples.complete.statements)) dead.1

theorem case_561_omitting_reachable_successor_fails : (
¬ CWE.StatementReachability.Examples.omittedReachable.certifies 2
) :=
by decide

theorem case_561_omitting_entry_fails : (
¬ CWE.StatementReachability.Examples.noEntry.certifies 3
) :=
by decide

end VulnologyTests.Proofs.StatementReachabilityExamples
