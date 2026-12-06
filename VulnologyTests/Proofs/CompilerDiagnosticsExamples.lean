import VulnologyExamples.CompilerDiagnosticsExamples

namespace VulnologyTests.Proofs.CompilerDiagnosticsExamples

theorem case_1127_effective_disabled_and_demoted : (
CWE.CompilerDiagnostics.belowRequired CWE.CompilerDiagnostics.Examples.approval (some CWE.CompilerDiagnostics.Examples.below) = .ok [2, 3]
) :=
rfl

theorem case_1127_raising_a_level_meets_minimum : (
CWE.CompilerDiagnostics.belowRequired CWE.CompilerDiagnostics.Examples.approval (some CWE.CompilerDiagnostics.Examples.meets) = .ok []
) :=
rfl

theorem case_1127_missing_is_not_disabled : (
CWE.CompilerDiagnostics.belowRequired CWE.CompilerDiagnostics.Examples.approval (some CWE.CompilerDiagnostics.Examples.absent) = .error (.missingEffectiveLevel 3)
) :=
rfl

theorem case_1127_duplicate_observation_is_ambiguous : (
CWE.CompilerDiagnostics.belowRequired CWE.CompilerDiagnostics.Examples.approval (some CWE.CompilerDiagnostics.Examples.duplicate) = .error (.ambiguousEffectiveLevel 2)
) :=
rfl

theorem case_1127_known_shortfall_survives_unrelated_missing_level : (
CWE.CompilationWithInsufficientDiagnostics CWE.CompilerDiagnostics.Examples.approval (some CWE.CompilerDiagnostics.Examples.incomplete) ∧ CWE.CompilerDiagnostics.belowRequired CWE.CompilerDiagnostics.Examples.approval (some CWE.CompilerDiagnostics.Examples.incomplete) = .error (.missingEffectiveLevel 3)
) :=
by exact ⟨by decide, rfl⟩

theorem case_1127_missing_invocation_is_not_a_finding : (
¬ CWE.CompilationWithInsufficientDiagnostics CWE.CompilerDiagnostics.Examples.approval none
) :=
by decide

end VulnologyTests.Proofs.CompilerDiagnosticsExamples
