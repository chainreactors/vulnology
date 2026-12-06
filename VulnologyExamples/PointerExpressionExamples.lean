import Vulnology.CWE.PointerExpressionProtocol

namespace CWE.PointerExpressionExamples

open PointerExpressionProtocol

def environment : Environment := ⟨8⟩
def word : Pointer := ⟨1, 0, 64, 4⟩
def later : Pointer := ⟨1, 16, 64, 4⟩
def foreign : Pointer := ⟨2, 16, 64, 4⟩
def sizeRequest : Request := ⟨21, .dataSize word⟩
def advanceRequest : Request := ⟨22, .advanceBytes word 8⟩
def distanceRequest : Request := ⟨23, .sizeFromPointers word foreign⟩

theorem actual_pointer_size : SizeofPointerInsteadOfPointee
    (sizeModel pointerSize environment sizeRequest) () :=
  ⟨trivial, word, ⟨.value 8, rfl⟩, rfl⟩

theorem accidental_equal_size : SizeofPointerInsteadOfPointee
    (sizeModel pointerSize environment ⟨24, .dataSize { word with stride := 8 }⟩) () ∧
    run pointerSize environment ⟨24, .dataSize { word with stride := 8 }⟩ =
      .executed ⟨.sizeOfPointer { word with stride := 8 }, .value 8⟩ :=
  ⟨⟨trivial, { word with stride := 8 }, ⟨.value 8, rfl⟩, rfl⟩, rfl⟩

theorem wrong_byte_units : IncorrectPointerScaling
    (scaleModel elementScaled environment advanceRequest) () :=
  ⟨trivial, word, 8, 4, some 32, ⟨.value 32, rfl, rfl⟩, by decide⟩

theorem zero_does_not_repair_units : IncorrectPointerScaling
    (scaleModel elementScaled environment ⟨25, .advanceBytes word 0⟩) () ∧
    run elementScaled environment ⟨25, .advanceBytes word 0⟩ =
      .executed ⟨.advanced word 0 4, .value 0⟩ :=
  ⟨⟨trivial, word, 0, 4, some 0, ⟨.value 0, rfl, rfl⟩, by decide⟩, rfl⟩

theorem actual_foreign_subtraction : PointerSubtractionAcrossChunks
    (subtractionModel foreignDifference environment distanceRequest) () :=
  ⟨trivial, word, foreign, ⟨.undefined, rfl⟩, rfl, by decide⟩

theorem non_size_is_not_469 (program environment request) :
    ¬ PointerSubtractionAcrossChunks
      { subtractionModel program environment request with determinesSize := fun _ _ _ => False } () := by
  rintro ⟨_, _, _, _, size, _⟩
  exact size

theorem constant_no_operation (value environment request event outcome) :
    ¬ Actual (.constant value) environment request event outcome := by
  intro impossible; cases impossible

theorem query_available (environment : Environment) (pointer : Pointer) (occurrence : Nat)
    (abi : 0 < environment.pointerBytes) (layout : 0 < pointer.stride) :
    run repaired environment ⟨occurrence, .dataSize pointer⟩ =
      .executed ⟨.sizeOfPointee pointer, .value (pointer.stride : Int)⟩ := by
  simp [run, repaired, query, abi, layout]

theorem advance_available (environment : Environment) (pointer : Pointer) (occurrence : Nat) (amount : Int)
    (abi : 0 < environment.pointerBytes) (valid : Valid pointer)
    (bounds : PositionValid pointer (pointer.offset + amount)) :
    run repaired environment ⟨occurrence, .advanceBytes pointer amount⟩ =
      .executed ⟨.advanced pointer amount 1, .value (pointer.offset + amount)⟩ := by
  simp [run, repaired, advance, abi, valid, bounds]

theorem subtraction_available (environment : Environment) (left right : Pointer) (occurrence : Nat)
    (abi : 0 < environment.pointerBytes) (valid : Valid left ∧ Valid right)
    (types : left.stride = right.stride) (same : left.allocation = right.allocation)
    (snapshot : left.extent = right.extent) :
    run repaired environment ⟨occurrence, .sizeFromPointers left right⟩ =
      .executed ⟨.subtracted left right, .value ((right.offset - left.offset) / (left.stride : Int))⟩ := by
  simp [run, repaired, distance, abi, valid, types, same, snapshot]

end CWE.PointerExpressionExamples
