import Vulnology.CWE.PointerAssignmentProtocol

namespace CWE.PointerAssignmentExamples

open PointerAssignmentProtocol

def state : PointerAssignmentProtocol.State := ⟨[(2, 9), (7, 19)], [⟨1, 2, .returned⟩]⟩
def request : Request := ⟨11, 2⟩
def environment : Environment := ⟨some 4096⟩

theorem literal_has_real_effect :
    (apply (.literal 4096) none state request).2 = .assigned 4096 ∧
    List.lookup request.slot (apply (.literal 4096) none state request).1.cells = some 4096 ∧
    List.lookup 7 (apply (.literal 4096) none state request).1.cells = some 19 := by decide

theorem returned_constant_does_not_assign (environment state request address) :
    (apply (.constant address) environment state request).1.cells = state.cells ∧
      (apply (.constant address) environment state request).2 = .returned address := ⟨rfl, rfl⟩

theorem returned_constant_no_587 (environment state request address) :
    ¬ FixedNonNullPointerAssignment (model (.constant address) environment state request) () := by
  rintro ⟨_, _, _, ⟨impossible, _⟩, _⟩
  cases impossible

theorem dynamic_same_value_no_587 :
    ¬ FixedNonNullPointerAssignment (model .resolve (some environment) state request) () ∧
      (apply .resolve (some environment) state request).2 = .assigned 4096 ∧
      List.lookup request.slot (apply .resolve (some environment) state request).1.cells = some 4096 :=
  ⟨resolve_no_587 _ _ _, rfl, write_lookup _ _ _⟩

theorem unknown_environment_audited (state request) :
    execute .resolve (apply .resolve) none state request =
      ({ state with audit := state.audit ++ [⟨request.occurrence, request.slot, .error .unknownEnvironment⟩] },
        .error .unknownEnvironment) := rfl

theorem unresolved_address_audited (state request) :
    execute .resolve (apply .resolve) (some ⟨none⟩) state request =
      ({ state with audit := state.audit ++ [⟨request.occurrence, request.slot, .error .unresolvedAddress⟩] },
        .error .unresolvedAddress) := rfl

end CWE.PointerAssignmentExamples
