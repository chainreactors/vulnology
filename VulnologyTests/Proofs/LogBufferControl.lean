import Vulnology.CWE.LogBufferControl

namespace VulnologyTests.Proofs.LogBufferControl

theorem case_779_to_400_measured_log_buffer_violates_its_occupancy_policy : (
open CWE in ∀ {C R : Type} (h : LogHandling C R) c start cap obs,
  LoggingOfExcessiveData h c → 0 < h.amount c → obs = some (start + h.amount c) →
  (∀ a, start + a ≤ cap → h.acceptableAmount c a) →
  ImproperLimitedResourceControl (h.buffer c start cap obs)
) :=
open CWE in fun _ _ _ _ _ => LogHandling.excessiveLog_implies_uncontrolledBuffer

end VulnologyTests.Proofs.LogBufferControl
