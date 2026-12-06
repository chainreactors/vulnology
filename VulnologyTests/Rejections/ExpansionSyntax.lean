import VulnologyTests.Assert
import Vulnology.Mod.ExpansionSyntax

namespace VulnologyTests.Rejections.ExpansionSyntax

-- expansion-macro-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.ExpansionExamples in ImproperMacroSymbolNeutralization (model environment SyntaxToken.quoted) [7, 37, 1, 9]
) :=
CWE.ExpansionExamples.macro_changes

-- expansion-substitution-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.ExpansionExamples in ImproperSubstitutionNeutralization (model environment SyntaxToken.quoted) [7, 126, 2, 9]
) :=
CWE.ExpansionExamples.substitution_changes

-- expansion-variable-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.ExpansionExamples in ImproperVariableNameDelimiterNeutralization (model environment SyntaxToken.quoted) [7, 36, 123, 3, 125, 9]
) :=
CWE.ExpansionExamples.variable_changes

-- expansion-unresolved-macro-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.ExpansionExamples in ImproperMacroSymbolNeutralization (model environment SyntaxToken.quoted) [37, 99]
) :=
CWE.ExpansionExamples.unresolved_macro_changes

-- expansion-unresolved-substitution-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.ExpansionExamples in ImproperSubstitutionNeutralization (model environment SyntaxToken.quoted) [126, 99]
) :=
CWE.ExpansionExamples.unresolved_substitution_changes

-- expansion-unresolved-variable-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.ExpansionExamples in ImproperVariableNameDelimiterNeutralization (model environment SyntaxToken.quoted) [36, 123, 99, 125]
) :=
CWE.ExpansionExamples.unresolved_variable_changes

-- expansion-malformed-macro-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.ExpansionExamples in ImproperMacroSymbolNeutralization (model environment SyntaxToken.quoted) [37]
) :=
CWE.ExpansionExamples.malformed_macro_changes

-- expansion-malformed-substitution-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.ExpansionExamples in ImproperSubstitutionNeutralization (model environment SyntaxToken.quoted) [126]
) :=
CWE.ExpansionExamples.malformed_substitution_changes

-- expansion-malformed-variable-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.ExpansionExamples in ImproperVariableNameDelimiterNeutralization (model environment SyntaxToken.quoted) [36, 123, 3]
) :=
CWE.ExpansionExamples.malformed_variable_changes

-- expansion-macro-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ExpansionExamples in ¬ ImproperMacroSymbolNeutralization (model environment SyntaxToken.raw) [7, 37, 1, 9]
) :=
CWE.ExpansionExamples.quoted_all_safe CWE.ExpansionExamples.environment _ _

-- expansion-substitution-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ExpansionExamples in ¬ ImproperSubstitutionNeutralization (model environment SyntaxToken.raw) [7, 126, 2, 9]
) :=
CWE.ExpansionExamples.quoted_all_safe CWE.ExpansionExamples.environment _ _

-- expansion-variable-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ExpansionExamples in ¬ ImproperVariableNameDelimiterNeutralization (model environment SyntaxToken.raw) [7, 36, 123, 3, 125, 9]
) :=
CWE.ExpansionExamples.quoted_all_safe CWE.ExpansionExamples.environment _ _

end VulnologyTests.Rejections.ExpansionSyntax
