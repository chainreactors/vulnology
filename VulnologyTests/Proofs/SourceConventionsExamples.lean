import VulnologyExamples.SourceConventionsExamples

namespace VulnologyTests.Proofs.SourceConventionsExamples

theorem case_1076_non_source_convention : (
CWE.InsufficientAdherenceToConventions CWE.Conventions.Examples.design ∧ ¬ CWE.InappropriateSourceCodeStyle CWE.Conventions.Examples.design
) :=
by decide

theorem case_1076_outside_scope_is_not_compliant : (
CWE.Conventions.Examples.outside.check "other" = .error .outsideScope ∧ ¬ CWE.Conventions.Examples.outside.conforms "other"
) :=
by exact ⟨rfl, by decide⟩

theorem case_1078_open_ended_style_facet : (
CWE.InappropriateSourceCodeStyle CWE.Conventions.Examples.formattingOnly ∧ ¬ CWE.InappropriateWhitespaceStyle CWE.Conventions.Examples.formattingOnly ∧ ¬ CWE.SourceElementMissingStandardPrologue CWE.Conventions.Examples.formattingOnly
) :=
by decide

theorem case_1114_blank_lines_do_not_contribute_indentation : (
CWE.Conventions.Examples.spaces.check ⟨"scope", "\t  \n  code\n\tcode\n"⟩ = .ok [3] ∧ CWE.Conventions.Examples.trailing.check ⟨"scope", "\t  \n  code\n\tcode\n"⟩ = .ok [1]
) :=
⟨rfl, rfl⟩

theorem case_1114_bare_cr_identifies_its_line : (
CWE.Conventions.Examples.spaces.check ⟨"scope", "a\nb\rc"⟩ = .error (.inspection (.unsupportedSeparator 2))
) :=
rfl

theorem case_1115_prologue_is_exact : (
CWE.Conventions.Examples.header.check ⟨"scope", "// purpose: demo extra\n"⟩ = .ok [1]
) :=
rfl

theorem case_1115_empty_standard_is_invalid : (
(CWE.Conventions.Text.Source.RuleInput.requirement ⟨"header", "standard-prologue", some [""]⟩).toOption.isNone = true
) :=
rfl

theorem case_1076_design_rule_outside_source_code : (
open CWE CWE.Conventions.Examples in InsufficientAdherenceToConventions design ∧ ¬ InappropriateSourceCodeStyle design
) :=
by decide

end VulnologyTests.Proofs.SourceConventionsExamples
