import Vulnology.Mod.StorageMediumProperties

namespace CWE.StorageMediumBoundaryExamples

open StorageMediumOperations FileStoreOperations

def codec : Codec := ⟨[(700,.clear 7),(800,.publicEncoding 7),(900,.idealSealed 50 7),(901,.weakCipher 7),(0,.clear 0)]⟩
def store : FileInformationRuntime.Store :=
  [⟨0,none,0,.directory⟩,⟨1,some 0,10,.data [700]⟩]
def routes : List (FileInformationRuntime.Path × FileInformationRuntime.Route) :=
  [([], .direct),([10],.direct),([20],.alias [10]),([30],.direct)]
def writable : List (FileInformationRuntime.Path × Bool) := [([],true),([10],true),([30],true)]
def heapEnvironment : TypedResourceProtocol.Environment :=
  ⟨some [⟨1,.structure,1,1⟩],some [⟨.structure 1,1,.structure 1,1,.field 0⟩]⟩
def pointer : TypedResourceProtocol.Pointer := ⟨0,1,⟨.structure 1,some 1⟩,none⟩
def allocated : TypedResourceProtocol.State :=
  (TypedResourceProtocol.allocate heapEnvironment TypedResourceProtocol.initial ⟨0,.structure 1,1,[700]⟩).1

theorem carrier_handles_are_actual_representations_not_information :
    validateCodec codec = .ok () ∧ encode codec (.idealSealed 50 7) = .ok 900 ∧
    decode codec 900 = .ok (.idealSealed 50 7) ∧
    DataProtectionProtocol.recoverCarrier StorageMediumOperations.Failure.unknownCarrier (some []) 3 (.idealSealed 50 7) = .ok none ∧
    DataProtectionProtocol.recoverCarrier StorageMediumOperations.Failure.unknownCarrier (some [(3,50)]) 3 (.idealSealed 50 7) = .ok (some 7) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem unknown_and_ambiguous_carriers_are_errors :
    decode codec 999 = .error .unknownCarrier ∧
    validateCodec ⟨[(1,.clear 7),(1,.clear 8)]⟩ = .error .duplicateCarrierHandle ∧
    validateCodec ⟨[(1,.clear 7),(2,.clear 7)]⟩ = .error .duplicateCarrierEncoding ∧
    decodeWord codec (-1) = .error .negativeHandle := ⟨rfl,rfl,rfl,rfl⟩

theorem write_through_alias_updates_the_authoritative_node :
    writeFile routes writable store [20] (.data [900]) =
      .ok [⟨0,none,0,.directory⟩,⟨1,some 0,10,.data [900]⟩] := rfl

theorem create_uses_real_parent_and_new_node :
    createFile routes writable store [] 30 2 (.data [900]) =
      .ok (store ++ [⟨2,some 0,30,.data [900]⟩]) := rfl

theorem delete_alias_removes_target_and_existing_handle_becomes_stale :
    removeLeaf routes writable store [20] = .ok [⟨0,none,0,.directory⟩] ∧
    FileInformationRuntime.held ⟨[⟨0,none,0,.directory⟩],[⟨4,[10],1⟩],[]⟩ 4 = .error .unknownPath ∧
    FileInformationRuntime.resolveWithRoutes routes [⟨0,none,0,.directory⟩] [20] = .error .unknownPath := ⟨rfl,rfl,rfl⟩

theorem empty_write_policy_is_unknown_not_denial :
    writeFile routes [] store [10] (.data [900]) = .error (.file .unknownPermission) ∧
    writeFile routes [([10],false)] store [10] (.data [900]) = .error (.file .denied) := ⟨rfl,rfl⟩

theorem complete_heap_write_changes_actual_words :
    ((writeWords heapEnvironment allocated pointer [900]).toOption.map fun actual =>
      (TypedResourceProtocol.lookupAddress actual.resources 0).map TypedResourceProtocol.Resource.words) = some (some [900]) := rfl

theorem heap_write_checks_current_extent_and_lifetime :
    (writeWords heapEnvironment allocated pointer [700,900]).toOption = none ∧
    (writeWords heapEnvironment (TypedResourceProtocol.release allocated pointer).1 pointer [900]).toOption = none ∧
    (writeWords heapEnvironment
      (TypedResourceProtocol.allocate heapEnvironment (TypedResourceProtocol.release allocated pointer).1
        ⟨0,.structure 1,1,[901]⟩).1 pointer [900]).toOption = none := ⟨rfl,rfl,rfl⟩

end CWE.StorageMediumBoundaryExamples
