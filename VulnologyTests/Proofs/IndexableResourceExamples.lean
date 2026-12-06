import VulnologyExamples.IndexableResourceExamples

namespace VulnologyTests.Proofs.IndexableResourceExamples

theorem indexable_resource_file_read_at_end : (
open CWE CWE.IndexableResourceExamples in IncorrectAccessOfIndexableResource (file 7 .read 3 true) 3
) :=
CWE.IndexableResourceExamples.file_read_at_end

theorem indexable_resource_file_append_at_end : (
open CWE CWE.IndexableResourceExamples in ¬ IncorrectAccessOfIndexableResource (file 7 .append 3 true) 3
) :=
CWE.IndexableResourceExamples.file_append_at_end

theorem indexable_resource_file_last_record : (
open CWE CWE.IndexableResourceExamples in ¬ IncorrectAccessOfIndexableResource (file 7 .read 2 true) 3
) :=
CWE.IndexableResourceExamples.file_read_last_record

theorem indexable_resource_denied_read : (
open CWE CWE.IndexableResourceExamples in ¬ IncorrectAccessOfIndexableResource (file 7 .read 3 false) 3
) :=
CWE.IndexableResourceExamples.denied_read

theorem indexable_resource_other_file_version : (
open CWE CWE.IndexableResourceExamples in ¬ IncorrectAccessOfIndexableResource (file 8 .read 3 true) 3
) :=
CWE.IndexableResourceExamples.other_version

theorem indexable_resource_reachable_truncation : (
open CWE CWE.IndexableResourceExamples in ¬ IncorrectAccessOfIndexableResource (file 7 .read 3 true) 4 ∧ ImproperResourceControl ((file 7 .read 3 true).protocol truncate) 4
) :=
CWE.IndexableResourceExamples.truncate_exposes_previously_valid_read

theorem indexable_resource_unreachable_truncation : (
open CWE CWE.IndexableResourceExamples in ¬ ImproperResourceControl ((file 7 .read 3 true).protocol (fun _ (_ : Unit) _ => False)) 4
) :=
CWE.IndexableResourceExamples.stationary_safe

end VulnologyTests.Proofs.IndexableResourceExamples
