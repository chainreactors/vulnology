import Vulnology.CWE.BufferOperationSource

namespace VulnologyTests.Proofs.BufferOperationSource

theorem buffer_operation_exact_read_split : (
open CWE CWE.BufferAccessSource CWE.BufferAccessSource.OperationRule in ∀ e : Evidence, check .outsideRead e = true ↔ check .overread e = true ∨ check .underread e = true
) :=
open CWE CWE.BufferAccessSource CWE.BufferAccessSource.OperationRule in outsideRead_iff_children

theorem buffer_operation_underwrite_parent : (
open CWE CWE.BufferAccessSource CWE.BufferAccessSource.OperationRule in ∀ e : Evidence, check .underwrite e = true → check .outsideWrite e = true
) :=
open CWE CWE.BufferAccessSource CWE.BufferAccessSource.OperationRule in fun _ h => outsideWrite_of_underwrite h

end VulnologyTests.Proofs.BufferOperationSource
