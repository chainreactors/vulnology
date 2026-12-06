import Vulnology.CWE.StorageMediumSourceExamples.SealedFile

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_SealedFile

theorem storage_medium_sealed_file : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ other critical, ¬ CleartextSensitiveFileOrDiskStorage (mediaModel sealedFileAdmission other critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in sealedFile_is_not_313

end VulnologyTests.Proofs.StorageMediumSourceExamples_SealedFile
