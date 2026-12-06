import VulnologyTests.Assert
import Vulnology.Mod.CharacterSequences

namespace VulnologyTests.Rejections.CharacterSequences

-- sequence-escape-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.CharacterSequenceExamples in ImproperCharacterSequenceNeutralization (model SyntaxToken.quoted) [7, 27, 8, 9]
) :=
CWE.CharacterSequenceExamples.escape_changes

-- sequence-meta-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.CharacterSequenceExamples in ImproperCharacterSequenceNeutralization (model SyntaxToken.quoted) [7, 37, 1, 8, 0, 9]
) :=
CWE.CharacterSequenceExamples.meta_changes

-- sequence-control-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.CharacterSequenceExamples in ImproperCharacterSequenceNeutralization (model SyntaxToken.quoted) [7, 94, 75, 8]
) :=
CWE.CharacterSequenceExamples.control_changes

-- sequence-control-no-op-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.CharacterSequenceExamples in ImproperCharacterSequenceNeutralization (model SyntaxToken.quoted) [94, 75]
) :=
CWE.CharacterSequenceExamples.no_op_control_still_changes_interpretation

-- sequence-malformed-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.CharacterSequenceExamples in ImproperCharacterSequenceNeutralization (model SyntaxToken.quoted) [7, 27]
) :=
CWE.CharacterSequenceExamples.malformed_escape_changes

-- sequence-permitted-overclaim
expect_proof_error
example : (
open CWE CWE.CharacterSequenceExamples in ImproperCharacterSequenceNeutralization permitted [7, 27, 8, 9]
) :=
CWE.CharacterSequenceExamples.escape_changes

-- sequence-no-observation-overclaim
expect_proof_error
example : (
open CWE CWE.CharacterSequenceExamples in ImproperCharacterSequenceNeutralization missingObservation [7, 27, 8, 9]
) :=
CWE.CharacterSequenceExamples.escape_changes

-- sequence-other-wire-overclaim
expect_proof_error
example : (
open CWE CWE.CharacterSequenceExamples in ImproperCharacterSequenceNeutralization otherWire [7, 27, 8, 9]
) :=
CWE.CharacterSequenceExamples.escape_changes

-- sequence-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.CharacterSequenceExamples in ¬ ImproperCharacterSequenceNeutralization (model SyntaxToken.raw) [7, 27, 8, 9]
) :=
CWE.CharacterSequenceExamples.quoted_all_safe [7, 27, 8, 9]

end VulnologyTests.Rejections.CharacterSequences
