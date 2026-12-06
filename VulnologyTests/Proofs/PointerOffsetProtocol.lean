import Vulnology.CWE.PointerOffsetProtocol

namespace VulnologyTests.Proofs.PointerOffsetProtocol

theorem pointer_offset_all_checked_ranges : (
open CWE CWE.PointerExpressionProtocol in ∀ environment request, ¬ OutOfRangePointerOffset (offsetModel repaired environment request PositionValid) ()
) :=
by exact CWE.PointerExpressionProtocol.repaired_no_823

end VulnologyTests.Proofs.PointerOffsetProtocol
