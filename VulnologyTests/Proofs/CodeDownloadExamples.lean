import VulnologyExamples.CodeDownloadExamples

namespace VulnologyTests.Proofs.CodeDownloadExamples

theorem case_494_executable : (
open CWE in open CWE.CodeDownloadExamples in DownloadOfCodeWithoutIntegrityCheck (delivery .executable true false) () ()
) :=
CWE.CodeDownloadExamples.executable

theorem case_494_plain_data : (
open CWE in open CWE.CodeDownloadExamples in ¬ DownloadOfCodeWithoutIntegrityCheck (delivery .data false false) () ()
) :=
CWE.CodeDownloadExamples.plainData

theorem case_494_genuine_artifact : (
open CWE in open CWE.CodeDownloadExamples in DownloadOfCodeWithoutIntegrityCheck (delivery .executable true false) () () ∧ ¬ InsufficientVerificationOfDataAuthenticity genuine ()
) :=
CWE.CodeDownloadExamples.genuine_unchecked

theorem case_494_no_unintended_control : (
open CWE in open CWE.CodeDownloadExamples in DownloadOfCodeWithoutIntegrityCheck (delivery .executable true false) () () ∧ ¬ IncorrectResourceTransferBetweenSpheres confined
) :=
CWE.CodeDownloadExamples.confined_execution

end VulnologyTests.Proofs.CodeDownloadExamples
