import Vulnology.CWE.StorageMediumSourceExamples.RawExecutable

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_RawExecutable

theorem storage_medium_raw_executable : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ other critical, CleartextSensitiveExecutableStorage (mediaModel rawImageAdmission other critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in rawImage_is_318

end VulnologyTests.Proofs.StorageMediumSourceExamples_RawExecutable
