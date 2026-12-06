import VulnologyTests.Assert
import Vulnology.Mod.SpecialElementSyntax

namespace VulnologyTests.Rejections.SpecialElementSyntax

-- syntax-handling-legal-structure-overclaim
expect_proof_error
example : (
CWE.ImproperSyntacticStructureHandling (CWE.SyntaxHandlingExamples.model CWE.NeutralizationExamples.raw 2) [7, 0, 8]
) :=
CWE.SyntaxHandlingExamples.invalid_records

-- syntax-handling-raw-safe-overclaim
expect_proof_error
example : (
¬ CWE.ImproperSyntacticStructureHandling (CWE.SyntaxHandlingExamples.model CWE.NeutralizationExamples.raw 1) [7, 0, 8]
) :=
CWE.SyntaxHandlingExamples.encoded_all_safe [7, 0, 8] 1

-- syntax-handling-quoted-unsafe-overclaim
expect_proof_error
example : (
CWE.ImproperSyntacticStructureHandling (CWE.SyntaxHandlingExamples.model CWE.NeutralizationExamples.quoted 1) [7, 0, 8]
) :=
CWE.SyntaxHandlingExamples.invalid_records

-- syntax-handling-rejection-overclaim
expect_proof_error
example : (
CWE.ImproperSyntacticStructureHandling CWE.SyntaxHandlingExamples.rejecting [7, 0, 8]
) :=
CWE.SyntaxHandlingExamples.invalid_records

-- syntax-handling-other-wire-overclaim
expect_proof_error
example : (
CWE.ImproperSyntacticStructureHandling CWE.SpecialElementValidityExamples.invalidOtherWire.syntaxHandling [7, 0, 8]
) :=
CWE.SyntaxHandlingExamples.invalid_records

-- syntax-handling-other-outcome-overclaim
expect_proof_error
example : (
CWE.ImproperSyntacticStructureHandling CWE.SpecialElementValidityExamples.invalidOtherOutcome.syntaxHandling [7, 0, 8]
) :=
CWE.SyntaxHandlingExamples.invalid_records

end VulnologyTests.Rejections.SpecialElementSyntax
