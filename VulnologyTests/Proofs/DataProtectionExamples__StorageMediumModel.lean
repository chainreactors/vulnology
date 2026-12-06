import VulnologyExamples.DataProtectionExamples
import Vulnology.CWE.StorageMediumModel

namespace VulnologyTests.Proofs.DataProtectionExamples__StorageMediumModel

theorem case_312_authorized_external_read_without_write_capability : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in
  let request := { stored with authorized := [(9, 2)] }
  let access : StorageAccessControl Unit Nat Carrier Nat Nat Nat :=
    ⟨disclosure raw request, fun _ _ => False, fun _ _ => False⟩
  CleartextStorageInAnotherControlSphere (storage raw request) () ∧ ¬ InsecureSensitiveStorage access ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by
  refine ⟨other_sphere_not_necessarily_unauthorized.1, protectedReads_and_authorizedWrites_exclude_insecureStorage ?_ ?_⟩
  · intro carrier resource actor present observed recovered
    have member : (actor, DataLocation.stored resource) ∈ ([(9, .stored 3)] : List (Nat × DataLocation Nat Nat)) := observed.1
    have same := (List.mem_singleton.mp member)
    change (actor, 2) ∈ [(9, 2)]
    have actorId : actor = 9 := congrArg Prod.fst same
    rw [actorId]
    exact List.mem_singleton_self _
  · exact fun _ _ _ _ impossible => impossible

end VulnologyTests.Proofs.DataProtectionExamples__StorageMediumModel
