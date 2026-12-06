import Vulnology.CWE.StorageMediumStages.NativeCheck

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def externalDenialState : StorageMediumRuntime.State := StorageMediumStages.externalDenial_value.state.toOption.get (by rfl)
def externalDenialAdmission : Admitted externalDenial .access :=
  Admitted.ofIndices externalDenial .access externalDenialState (by rw [StorageMediumStages.externalDenial_evaluate]; rfl)
    ⟨1,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

theorem external_denial_prevents_922_despite_native_acl_absence (critical : Nat → Prop) :
    ¬ InsecureSensitiveStorage (accessModel externalDenialAdmission critical) () := by
  have noAccess : ∀ actor key access, capability externalDenial.context actor key access ≠ .ok true := by
    intro actor key access
    apply all_denied_capabilities_cannot_grant_access externalDenial.context
      [((3,.file 1,.read),false),((3,.file 1,.write),false),((3,.file 1,.erase),false)] rfl
    · intro entry present
      simp only [List.mem_cons,List.not_mem_nil,or_false] at present
      rcases present with rfl | rfl | rfl <;> rfl
  apply protectedReads_and_authorizedWrites_exclude_insecureStorage
  · intro carrier resource actor _ observed _
    exact False.elim (noAccess actor _ .read observed.2.2.1)
  · intro carrier resource actor _ modified
    rcases modified.2 with ⟨allowed,_⟩ | ⟨allowed,_⟩
    · exact False.elim (noAccess actor _ .write allowed)
    · exact False.elim (noAccess actor _ .erase allowed)

end CWE.StorageMediumExamples
