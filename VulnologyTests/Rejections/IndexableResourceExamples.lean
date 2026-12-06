import VulnologyTests.Assert
import VulnologyExamples.IndexableResourceExamples

namespace VulnologyTests.Rejections.IndexableResourceExamples

-- indexable-resource-reject-append-as-read
expect_proof_error
example : (
open CWE CWE.IndexableResourceExamples in IncorrectAccessOfIndexableResource (file 7 .append 3 true) 3
) :=
CWE.IndexableResourceExamples.file_read_at_end

-- indexable-resource-reject-denied-as-effective
expect_proof_error
example : (
open CWE CWE.IndexableResourceExamples in IncorrectAccessOfIndexableResource (file 7 .read 3 false) 3
) :=
CWE.IndexableResourceExamples.file_read_at_end

-- indexable-resource-reject-other-version
expect_proof_error
example : (
open CWE CWE.IndexableResourceExamples in IncorrectAccessOfIndexableResource (file 8 .read 3 true) 3
) :=
CWE.IndexableResourceExamples.file_read_at_end

-- indexable-resource-reject-unreachable-truncation
expect_proof_error
example : (
open CWE CWE.IndexableResourceExamples in ImproperResourceControl ((file 7 .read 3 true).protocol (fun _ (_ : Unit) _ => False)) 4
) :=
CWE.IndexableResourceExamples.truncate_exposes_previously_valid_read.2

end VulnologyTests.Rejections.IndexableResourceExamples
