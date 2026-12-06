import Vulnology.CWE.HandleReference

namespace VulnologyTests.Proofs.HandleReference

theorem case_773_to_771 : (
open CWE CWE.HandleReference in ∀ {R T H : Type} {m : ReferenceReclamation R T H} {opened r t}, MissingReferenceToActiveFileHandle m opened r t → MissingReferenceToActiveAllocatedResource m r t
) :=
CWE.HandleReference.to_771

theorem case_773_available : (
open CWE CWE.HandleReference in ∀ {R T H : Type} {m : ReferenceReclamation R T H} {opened r t}, m.reclaimable r t none → ¬ MissingReferenceToActiveFileHandle m opened r t
) :=
CWE.HandleReference.usable

theorem case_773_lost_handle : (
open CWE CWE.HandleReference in (Window.mk 7 (.openHandle 7) false false true).missing
) :=
CWE.HandleReference.lost_opening

theorem case_773_other_resource : (
open CWE CWE.HandleReference in let w := Window.mk 7 (.allocate 7 12) false false true; MissingReferenceToActiveAllocatedResource w.refs w.generation w.moment ∧ ¬ w.missing
) :=
CWE.HandleReference.other_resource

theorem case_773_wrong_generation : (
open CWE CWE.HandleReference in ¬ (Window.mk 8 (.openHandle 7) false false true).missing
) :=
CWE.HandleReference.wrong_generation

end VulnologyTests.Proofs.HandleReference
