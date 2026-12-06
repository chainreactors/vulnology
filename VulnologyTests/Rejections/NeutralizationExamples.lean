import VulnologyTests.Assert
import VulnologyExamples.NeutralizationExamples

namespace VulnologyTests.Rejections.NeutralizationExamples

-- quoted-injection-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples in DownstreamInjection (elements quoted) [7,0,8]
) :=
CWE.NeutralizationExamples.constructed_output_injection

-- custom-is-os-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples in OSCommandInjection (command (.other "custom protocol")) [7,0,8]
) :=
by exact ⟨CWE.NeutralizationExamples.command_injection _, rfl⟩

-- ldap-is-sql-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples in SQLInjection (query (.other "LDAP")) [7,0,8]
) :=
by exact ⟨CWE.NeutralizationExamples.query_injection _, rfl⟩

-- generation-is-eval-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples in DynamicCodeInjection (code .generated) [7,0,8]
) :=
by exact ⟨CWE.NeutralizationExamples.code_injection _, rfl⟩

-- eval-is-saved-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples in SavedCodeInjection (code .dynamicEvaluation) [7,0,8]
) :=
by exact ⟨CWE.NeutralizationExamples.code_injection _, rfl⟩

-- injection-is-encoding-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples in ImproperOutputEncoding sameStructure [7,0,8]
) :=
CWE.NeutralizationExamples.output_structure_changed

-- quoted-boundary-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples in ImproperNeutralization (flow quoted) [7,0,8]
) :=
CWE.NeutralizationExamples.unquoted_output_violates_boundary

-- command-label-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples in OSCommandInjection commandLabelOnly [7,0,8]
) :=
CWE.NeutralizationExamples.os_command_context

-- query-label-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples in SQLInjection queryLabelOnly [7,0,8]
) :=
CWE.NeutralizationExamples.sql_query_context

-- code-label-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples in DynamicCodeInjection codeLabelOnly [7,0,8]
) :=
CWE.NeutralizationExamples.dynamic_code_context

-- query-other-wire-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples in SQLInjection queryOnOtherWire [7,0,8]
) :=
CWE.NeutralizationExamples.sql_query_context

-- special-element-quoted-input-overclaim
expect_proof_error
example : (
CWE.ImproperSpecialElementNeutralization (CWE.NeutralizationExamples.elements CWE.NeutralizationExamples.quoted) [7,0,8]
) :=
CWE.NeutralizationExamples.unquoted_separator_changes_interpretation

end VulnologyTests.Rejections.NeutralizationExamples
