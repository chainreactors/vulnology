import Vulnology.CWE.StorageMediumSourceExamples.RawFile

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_RawFile

theorem storage_medium_raw_file : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ other critical, CleartextSensitiveFileOrDiskStorage (mediaModel rawFileAdmission other critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in rawFile_is_313

end VulnologyTests.Proofs.StorageMediumSourceExamples_RawFile
