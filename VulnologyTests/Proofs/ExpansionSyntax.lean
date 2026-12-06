import Vulnology.Mod.ExpansionSyntax

namespace VulnologyTests.Proofs.ExpansionSyntax

theorem expansion_macro : (
open CWE CWE.ExpansionExamples in ImproperMacroSymbolNeutralization (model environment SyntaxToken.raw) [7, 37, 1, 9]
) :=
CWE.ExpansionExamples.macro_changes

theorem expansion_substitution : (
open CWE CWE.ExpansionExamples in ImproperSubstitutionNeutralization (model environment SyntaxToken.raw) [7, 126, 2, 9]
) :=
CWE.ExpansionExamples.substitution_changes

theorem expansion_variable : (
open CWE CWE.ExpansionExamples in ImproperVariableNameDelimiterNeutralization (model environment SyntaxToken.raw) [7, 36, 123, 3, 125, 9]
) :=
CWE.ExpansionExamples.variable_changes

theorem expansion_unresolved_macro : (
open CWE CWE.ExpansionExamples in ImproperMacroSymbolNeutralization (model environment SyntaxToken.raw) [37, 99]
) :=
CWE.ExpansionExamples.unresolved_macro_changes

theorem expansion_unresolved_substitution : (
open CWE CWE.ExpansionExamples in ImproperSubstitutionNeutralization (model environment SyntaxToken.raw) [126, 99]
) :=
CWE.ExpansionExamples.unresolved_substitution_changes

theorem expansion_unresolved_variable : (
open CWE CWE.ExpansionExamples in ImproperVariableNameDelimiterNeutralization (model environment SyntaxToken.raw) [36, 123, 99, 125]
) :=
CWE.ExpansionExamples.unresolved_variable_changes

theorem expansion_malformed_macro : (
open CWE CWE.ExpansionExamples in ImproperMacroSymbolNeutralization (model environment SyntaxToken.raw) [37]
) :=
CWE.ExpansionExamples.malformed_macro_changes

theorem expansion_malformed_substitution : (
open CWE CWE.ExpansionExamples in ImproperSubstitutionNeutralization (model environment SyntaxToken.raw) [126]
) :=
CWE.ExpansionExamples.malformed_substitution_changes

theorem expansion_malformed_variable : (
open CWE CWE.ExpansionExamples in ImproperVariableNameDelimiterNeutralization (model environment SyntaxToken.raw) [36, 123, 3]
) :=
CWE.ExpansionExamples.malformed_variable_changes

theorem expansion_quoted_all : (
open CWE CWE.ExpansionExamples in ∀ env input role, ¬ ((model env SyntaxToken.quoted).forRole role).Failure input
) :=
CWE.ExpansionExamples.quoted_all_safe

theorem expansion_no_reexecution : (
open CWE CWE.ExpansionExamples in (parse environment (SyntaxToken.raw [37, 4])).outcome = some [36, 123, 3, 125] ∧ (observe environment (SyntaxToken.raw [37, 4])).uses = [⟨⟨[37, 4], 0⟩, .macro 4 (some [36, 123, 3, 125])⟩]
) :=
CWE.ExpansionExamples.expansion_does_not_reexecute_output

theorem expansion_failed_stops : (
open CWE CWE.ExpansionExamples in (observe environment (SyntaxToken.raw [37, 99, 36, 123, 3, 125])).uses = [⟨⟨[37, 99], 0⟩, .macro 99 none⟩]
) :=
CWE.ExpansionExamples.failed_lookup_does_not_execute_suffix

theorem expansion_macro_not_variable : (
open CWE CWE.ExpansionExamples in ¬ ImproperVariableNameDelimiterNeutralization (model environment SyntaxToken.raw) [37, 1]
) :=
CWE.ExpansionExamples.macro_not_variable

theorem expansion_permitted : (
open CWE CWE.ExpansionExamples in ∀ input role, ¬ (ExpansionSyntax.forRole permitted role).Failure input
) :=
CWE.ExpansionExamples.permitted_expansions_safe

theorem expansion_coexist : (
open CWE CWE.ExpansionExamples in ImproperMacroSymbolNeutralization (model environment SyntaxToken.raw) [37, 1, 36, 123, 3, 125] ∧ ImproperVariableNameDelimiterNeutralization (model environment SyntaxToken.raw) [37, 1, 36, 123, 3, 125]
) :=
CWE.ExpansionExamples.macro_and_variable_coexist

theorem expansion_same_value : (
open CWE CWE.ExpansionExamples in ∀ role, ¬ ((model identityEnvironment SyntaxToken.raw).forRole role).Failure [37, 1]
) :=
CWE.ExpansionExamples.same_value_not_failure

theorem expansion_no_observation : (
open CWE CWE.ExpansionExamples in ∀ input role, ¬ (ExpansionSyntax.forRole missingObservation role).Failure input
) :=
CWE.ExpansionExamples.missing_observation_safe

theorem expansion_macro_lifts_138 : (
open CWE CWE.ExpansionExamples in ImproperSpecialElementNeutralization (elements environment SyntaxToken.raw) [7, 37, 1, 9]
) :=
CWE.macroNeutralization_implies_improperSpecialElementNeutralization CWE.ExpansionExamples.macro_changes

theorem expansion_substitution_lifts_138 : (
open CWE CWE.ExpansionExamples in ImproperSpecialElementNeutralization (elements environment SyntaxToken.raw) [7, 126, 2, 9]
) :=
CWE.substitutionNeutralization_implies_improperSpecialElementNeutralization CWE.ExpansionExamples.substitution_changes

theorem expansion_variableName_lifts_138 : (
open CWE CWE.ExpansionExamples in ImproperSpecialElementNeutralization (elements environment SyntaxToken.raw) [7, 36, 123, 3, 125, 9]
) :=
CWE.variableNameNeutralization_implies_improperSpecialElementNeutralization CWE.ExpansionExamples.variable_changes

theorem case_152_to_138 : (
open CWE in ∀ {Input Wire Meaning Token Name : Type} {m : ExpansionSyntax Input Wire Meaning Token Name} {input : Input}, ImproperMacroSymbolNeutralization m input → ImproperSpecialElementNeutralization m.observed.elements input
) :=
CWE.macroNeutralization_implies_improperSpecialElementNeutralization

theorem case_138_without_152 : (
open CWE CWE.ExpansionExamples in ImproperSpecialElementNeutralization permitted.observed.elements [7, 37, 1, 9] ∧ ¬ ImproperMacroSymbolNeutralization permitted [7, 37, 1, 9]
) :=
by
  have changed := CWE.macroNeutralization_implies_improperSpecialElementNeutralization CWE.ExpansionExamples.macro_changes
  exact ⟨changed, CWE.ExpansionExamples.permitted_expansions_safe _ .macro⟩

theorem case_153_to_138 : (
open CWE in ∀ {Input Wire Meaning Token Name : Type} {m : ExpansionSyntax Input Wire Meaning Token Name} {input : Input}, ImproperSubstitutionNeutralization m input → ImproperSpecialElementNeutralization m.observed.elements input
) :=
CWE.substitutionNeutralization_implies_improperSpecialElementNeutralization

theorem case_138_without_153 : (
open CWE CWE.ExpansionExamples in ImproperSpecialElementNeutralization permitted.observed.elements [7, 126, 2, 9] ∧ ¬ ImproperSubstitutionNeutralization permitted [7, 126, 2, 9]
) :=
by
  have changed := CWE.substitutionNeutralization_implies_improperSpecialElementNeutralization CWE.ExpansionExamples.substitution_changes
  exact ⟨changed, CWE.ExpansionExamples.permitted_expansions_safe _ .substitution⟩

theorem case_154_to_138 : (
open CWE in ∀ {Input Wire Meaning Token Name : Type} {m : ExpansionSyntax Input Wire Meaning Token Name} {input : Input}, ImproperVariableNameDelimiterNeutralization m input → ImproperSpecialElementNeutralization m.observed.elements input
) :=
CWE.variableNameNeutralization_implies_improperSpecialElementNeutralization

theorem case_138_without_154 : (
open CWE CWE.ExpansionExamples in ImproperSpecialElementNeutralization permitted.observed.elements [7, 36, 123, 3, 125, 9] ∧ ¬ ImproperVariableNameDelimiterNeutralization permitted [7, 36, 123, 3, 125, 9]
) :=
by
  have changed := CWE.variableNameNeutralization_implies_improperSpecialElementNeutralization CWE.ExpansionExamples.variable_changes
  exact ⟨changed, CWE.ExpansionExamples.permitted_expansions_safe _ .variableName⟩

end VulnologyTests.Proofs.ExpansionSyntax
