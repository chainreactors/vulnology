import Vulnology.CWE.StorageMediumFixtures
import Vulnology.CWE.StorageMediumSourceExamples.RawPassword
import Vulnology.CWE.StorageMediumSourceExamples.SealedPassword
import Vulnology.CWE.StorageMediumSourceExamples.RawFile
import Vulnology.CWE.StorageMediumSourceExamples.SealedFile
import Vulnology.CWE.StorageMediumSourceExamples.RawRegistry
import Vulnology.CWE.StorageMediumSourceExamples.SealedRegistry
import Vulnology.CWE.StorageMediumSourceExamples.RawMemory
import Vulnology.CWE.StorageMediumSourceExamples.SealedMemory
import Vulnology.CWE.StorageMediumSourceExamples.RawGui
import Vulnology.CWE.StorageMediumSourceExamples.SealedGui
import Vulnology.CWE.StorageMediumSourceExamples.RawExecutable
import Vulnology.CWE.StorageMediumSourceExamples.SealedExecutable
import Vulnology.CWE.StorageMediumSourceExamples.AbsentNativeAcl
import Vulnology.CWE.StorageMediumSourceExamples.PresentNativeAcl
import Vulnology.CWE.StorageMediumSourceExamples.SealedUnauthorizedErase
import Vulnology.CWE.StorageMediumSourceExamples.ExternalDenial
import VulnologyExamples.StorageMediumRuntimeExamples

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def encodedPasswordState : StorageMediumRuntime.State := StorageMediumStages.encodedPassword_value.state.toOption.get (by rfl)
def encodedPasswordAdmission : Admitted encodedPassword .password :=
  Admitted.ofIndices encodedPassword .password encodedPasswordState (by rw [StorageMediumStages.encodedPassword_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

def nonPasswordState : StorageMediumRuntime.State := StorageMediumStages.nonPassword_value.state.toOption.get (by rfl)
def nonPasswordAdmission : Admitted nonPassword .password :=
  Admitted.ofIndices nonPassword .password nonPasswordState (by rw [StorageMediumStages.nonPassword_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨1,by decide⟩ (by rfl) (by rfl)

theorem encodedPassword_is_256 (sensitive critical : Nat → Prop) :
    PlaintextPasswordStorage (passwordModel encodedPasswordAdmission sensitive critical) () := by
  apply (password_storage_iff encodedPasswordAdmission sensitive critical).mpr
  exact ⟨⟨[⟨44,.file [10],7⟩],rfl,⟨44,.file [10],7⟩,List.mem_cons_self,rfl⟩,True.intro⟩

theorem sensitive_nonpassword_is_not_256 (sensitive critical : Nat → Prop) :
    ¬ PlaintextPasswordStorage (passwordModel nonPasswordAdmission sensitive critical) () := by
  rintro ⟨⟨settings,valid,setting,present,same⟩,_⟩
  have actual : validatePasswords nonPassword.context nonPasswordAdmission.storage.snapshot =
      .ok [⟨44,.file [10],7⟩] := rfl
  rw [actual] at valid
  have identities := Except.ok.inj valid
  subst settings
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  subst setting
  change 7 = 8 at same
  contradiction

def unauthorizedReadState : StorageMediumRuntime.State := StorageMediumStages.unauthorizedRead_value.state.toOption.get (by rfl)
def unauthorizedReadAdmission : Admitted StorageMediumRuntimeExamples.unauthorizedRead .access :=
  Admitted.ofIndices StorageMediumRuntimeExamples.unauthorizedRead .access unauthorizedReadState
    (by rw [StorageMediumStages.unauthorizedRead_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

def sealedReadableState : StorageMediumRuntime.State := StorageMediumStages.sealedReadable_value.state.toOption.get (by rfl)
def sealedReadableAdmission : Admitted StorageMediumRuntimeExamples.sealedReadable .access :=
  Admitted.ofIndices StorageMediumRuntimeExamples.sealedReadable .access sealedReadableState
    (by rw [StorageMediumStages.sealedReadable_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

def historicalOriginalState : StorageMediumRuntime.State := StorageMediumStages.historicalPassword_value.state.toOption.get (by rfl)
def historicalOriginalAdmission : Admitted StorageMediumRuntimeExamples.historicalPassword .password :=
  Admitted.ofIndices StorageMediumRuntimeExamples.historicalPassword .password historicalOriginalState
    (by rw [StorageMediumStages.historicalPassword_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

def historicalUpdatedState : StorageMediumRuntime.State := StorageMediumStages.historicalPassword_value.state.toOption.get (by rfl)
def historicalUpdatedAdmission : Admitted StorageMediumRuntimeExamples.historicalPassword .password :=
  Admitted.ofIndices StorageMediumRuntimeExamples.historicalPassword .password historicalUpdatedState
    (by rw [StorageMediumStages.historicalPassword_evaluate]; rfl)
    ⟨1,by decide⟩ ⟨2,by decide⟩ (by rfl) (by rfl)

theorem unauthorized_actual_read_and_recovery_is_922 (critical : Nat → Prop) :
    InsecureSensitiveStorage (accessModel unauthorizedReadAdmission critical) () := by
  apply unauthorized_recovery_establishes_insecure_storage unauthorizedReadAdmission critical 3 rfl rfl rfl
  · exact ⟨⟨.file [10],.file 1,[700]⟩,
      .file ⟨[10],.data [700],[700]⟩,machineAt unauthorizedReadAdmission.storage.snapshot,rfl,rfl,List.mem_cons_self⟩
  · rfl

theorem sealed_readable_without_keys_or_modification_is_not_922 (critical : Nat → Prop) :
    ¬ InsecureSensitiveStorage (accessModel sealedReadableAdmission critical) () := by
  have noRecovery : ∀ observer, recoverCarrier (some []) observer (.idealSealed 50 7) = .ok none := by
    intro observer
    rfl
  have onlyActor : ∀ observer key access,
      capability StorageMediumRuntimeExamples.sealedReadable.context observer key access = .ok true → observer = 3 := by
    intro observer key access granted
    by_cases same : observer = 3
    · exact same
    · have missing : actor StorageMediumRuntimeExamples.sealedReadable.context observer = .error .unknownActor := by
        simp [actor,StorageMediumRuntimeExamples.sealedReadable,StorageMediumRuntimeExamples.unauthorizedRead,
          StorageMediumRuntimeExamples.context,CheckedInput.require,same,
          Bind.bind,Pure.pure,Except.instMonad,Except.bind,Except.pure]
        rfl
      simp only [capability,missing] at granted
      contradiction
  apply protectedReads_and_authorizedWrites_exclude_insecureStorage
  · intro carrier resource observer present _ recovered
    have sameCarrier := ((handling_present_iff sealedReadableAdmission
      (classified StorageMediumRuntimeExamples.sealedReadable.context) critical carrier (.stored resource)).mp present).1
    rw [sameCarrier] at recovered
    change recoverCarrier (some []) observer (.idealSealed 50 7) = .ok (some 7) at recovered
    rw [noRecovery observer] at recovered
    cases (Except.ok.inj recovered)
  · intro carrier resource observer _ modified
    rcases modified.2 with ⟨allowed,_⟩ | ⟨allowed,_⟩
    all_goals
      have same := onlyActor observer _ _ allowed
      subst observer
      change (Except.ok false : Except Failure Bool) = .ok true at allowed
      cases (Except.ok.inj allowed)

theorem historical_original_and_actual_updated_password_both_remain_256
    (sensitive critical : Nat → Prop) :
    PlaintextPasswordStorage (passwordModel historicalOriginalAdmission sensitive critical) () ∧
    PlaintextPasswordStorage (passwordModel historicalUpdatedAdmission sensitive critical) () := by
  constructor
  · apply (password_storage_iff historicalOriginalAdmission sensitive critical).mpr
    exact ⟨⟨[⟨44,.file [10],7⟩],rfl,⟨44,.file [10],7⟩,List.mem_cons_self,rfl⟩,True.intro⟩
  · apply (password_storage_iff historicalUpdatedAdmission sensitive critical).mpr
    exact ⟨⟨[⟨44,.file [10],8⟩],rfl,⟨44,.file [10],8⟩,List.mem_cons_self,rfl⟩,True.intro⟩

end CWE.StorageMediumExamples
