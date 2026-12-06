import VulnologyTests.Assert
import VulnologyExamples.IncorrectBufferLengthExamples

namespace VulnologyTests.Rejections.IncorrectBufferLengthExamples

-- incorrect-buffer-length-reject-fitting-length
expect_proof_error
example : (
open CWE CWE.IncorrectBufferLengthExamples in IncorrectBufferAccessLength fits.model ()
) :=
CWE.IncorrectBufferLengthExamples.actual_read_beyond_correct_length

-- incorrect-buffer-length-reject-wrong-without-overrun
expect_proof_error
example : (
open CWE CWE.IncorrectBufferLengthExamples in IncorrectBufferAccessLength wrongButFits.model ()
) :=
CWE.IncorrectBufferLengthExamples.actual_write_beyond_correct_length

-- incorrect-buffer-length-reject-future-as-actual
expect_proof_error
example : (
open CWE CWE.IncorrectBufferLengthExamples in IncorrectBufferAccessLength earlierPrefix.model ()
) :=
CWE.IncorrectBufferLengthExamples.actual_read_beyond_correct_length

-- incorrect-buffer-length-reject-empty-as-actual
expect_proof_error
example : (
open CWE CWE.IncorrectBufferLengthExamples in IncorrectBufferAccessLength noAccess.model ()
) :=
CWE.IncorrectBufferLengthExamples.actual_read_beyond_correct_length

-- incorrect-buffer-length-reject-independent-errors-as-cause
expect_proof_error
example : (
open CWE CWE.IncorrectBufferLengthExamples in IncorrectBufferAccessLength independentBadStart.model ()
) :=
CWE.IncorrectBufferLengthExamples.actual_read_beyond_correct_length

-- incorrect-buffer-length-reject-read-as-write
expect_proof_error
example : (
open CWE CWE.IncorrectBufferLengthExamples in longRead.access.writes () () 4
) :=
by exact ⟨rfl, 4, by decide, rfl⟩

end VulnologyTests.Rejections.IncorrectBufferLengthExamples
