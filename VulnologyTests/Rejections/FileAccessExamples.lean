import VulnologyTests.Assert
import VulnologyExamples.FileAccessExamples

namespace VulnologyTests.Rejections.FileAccessExamples

-- file-access-unknown-actor-default-overclaim
expect_proof_error
example : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (evaluate false {fileRequest with actor := none}).outcome = .done
) :=
by rfl

-- file-access-protected-unapproved-open-overclaim
expect_proof_error
example : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (evaluate true fileRequest).outcome = .done
) :=
by rfl

-- file-access-missing-listing-intent-is-denied-overclaim
expect_proof_error
example : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (approval {policy with listingIntent := []} (.indexed (directoryResource 2) 7 [])).toOption = some false
) :=
by rfl

-- file-access-incomplete-index-is-complete-overclaim
expect_proof_error
example : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in children (directoryResource 2) = []
) :=
by rfl

end VulnologyTests.Rejections.FileAccessExamples
