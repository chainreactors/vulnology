import VulnologyExamples.ExecutableRegexExamples

namespace VulnologyTests.Proofs.ExecutableRegexExamples

theorem case_624_embedded_operand : (
open CWE CWE.ExecutableRegex CWE.ExecutableRegex.Examples in ExecutableRegularExpressionError (use true false false) ()
) :=
CWE.ExecutableRegex.Examples.embedded_only

theorem case_624_enabled_by_modifier : (
open CWE CWE.ExecutableRegex CWE.ExecutableRegex.Examples in ExecutableRegularExpressionError (use false true true) ()
) :=
CWE.ExecutableRegex.Examples.modifier_only

theorem case_624_ordinary_modifier : (
open CWE CWE.ExecutableRegex CWE.ExecutableRegex.Examples in ¬ ExecutableRegularExpressionError (use false true false) ()
) :=
CWE.ExecutableRegex.Examples.ordinary_modifier

theorem case_624_trusted_input : (
open CWE CWE.ExecutableRegex CWE.ExecutableRegex.Examples in ¬ ExecutableRegularExpressionError ({use true true true with userControls := fun _ _ => False}) ()
) :=
CWE.ExecutableRegex.Examples.trusted_operand

theorem case_624_no_command_reader : (
open CWE CWE.ExecutableRegex CWE.ExecutableRegex.Examples in ∀ {Meaning : Type} (c : CommandFlow Unit Bool Meaning), (∀ p out, ¬ c.interpretCommand (c.language ()) p out) → ExecutableRegularExpressionError (use true false false) () ∧ ¬ CommandInjection c ()
) :=
CWE.ExecutableRegex.Examples.no_command

end VulnologyTests.Proofs.ExecutableRegexExamples
