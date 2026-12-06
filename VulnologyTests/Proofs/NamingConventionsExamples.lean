import VulnologyExamples.NamingConventionsExamples

namespace VulnologyTests.Proofs.NamingConventionsExamples

theorem case_1099_separate_roles : (
CWE.Conventions.Naming.Source.mismatches CWE.Conventions.Naming.Examples.policy CWE.Conventions.Naming.Examples.report CWE.Conventions.Naming.Examples.file = .ok []
) :=
rfl

theorem case_1099_switching_role_changes_result : (
CWE.Conventions.Naming.Source.mismatches { CWE.Conventions.Naming.Examples.policy with role := "callable" } CWE.Conventions.Naming.Examples.report CWE.Conventions.Naming.Examples.file = .ok [0]
) :=
rfl

theorem case_1099_unknown_format_is_not_compliance : (
CWE.Conventions.Naming.Source.mismatches { CWE.Conventions.Naming.Examples.policy with spelling := "unspecified" } CWE.Conventions.Naming.Examples.report CWE.Conventions.Naming.Examples.file = .error (.unknownSpelling "unspecified")
) :=
rfl

theorem case_1099_documentation_shares_naming_contract : (
CWE.InconsistentNamingConventions CWE.Conventions.Naming.Examples.documentation ∧ ¬ CWE.InappropriateSourceCodeStyle CWE.Conventions.Naming.Examples.documentation
) :=
by decide

theorem case_1099_snake_format_needs_nonempty_segments : (
CWE.Conventions.Naming.Format.lowerSnake.accepts "a__b".toList = false ∧ CWE.Conventions.Naming.Format.upperSnake.accepts "A1_B2".toList = true
) :=
⟨rfl, rfl⟩

end VulnologyTests.Proofs.NamingConventionsExamples
