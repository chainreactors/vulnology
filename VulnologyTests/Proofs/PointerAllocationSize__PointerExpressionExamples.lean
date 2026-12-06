import Vulnology.CWE.PointerAllocationSize
import VulnologyExamples.PointerExpressionExamples

namespace VulnologyTests.Proofs.PointerAllocationSize__PointerExpressionExamples

theorem case_467_and_131_pointer_width_short_of_required_buffer : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in SizeofPointerInsteadOfPointee (sizeModel pointerSize environment (⟨21, .dataSize { word with stride := 16 }⟩ : Request)) () ∧ IncorrectBufferSize (allocationSize pointerSize environment (⟨21, .dataSize { word with stride := 16 }⟩ : Request) (7 : Nat) 16 (some ⟨(⟨21, .dataSize { word with stride := 16 }⟩ : Request), 7, 8⟩)) ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by
  constructor
  · exact ⟨trivial, { word with stride := 16 }, ⟨.value 8, rfl⟩, rfl⟩
  · apply undersizedPointerResultUsedForAllocation
    · exact ⟨trivial, { word with stride := 16 }, ⟨.value 8, rfl⟩, rfl⟩
    · rfl
    · decide

theorem case_467_equal_width_meets_buffer_requirement : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in SizeofPointerInsteadOfPointee (sizeModel pointerSize environment (⟨21, .dataSize { word with stride := 8 }⟩ : Request)) () ∧ ¬ IncorrectBufferSize (allocationSize pointerSize environment (⟨21, .dataSize { word with stride := 8 }⟩ : Request) (7 : Nat) 8 (some ⟨(⟨21, .dataSize { word with stride := 8 }⟩ : Request), 7, 8⟩)) ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by
  refine ⟨⟨trivial, { word with stride := 8 }, ⟨.value 8, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨_, amount, _, used, wrong⟩
  have same : (8 : Int) = amount := congrArg BufferAllocationUse.amount (Option.some.inj used)
  subst amount
  exact wrong (show (8 : Int) ≤ 8 from by decide)

theorem case_467_short_result_consumed_by_another_request : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in SizeofPointerInsteadOfPointee (sizeModel pointerSize environment (⟨21, .dataSize { word with stride := 16 }⟩ : Request)) () ∧ ¬ IncorrectBufferSize (allocationSize pointerSize environment (⟨21, .dataSize { word with stride := 16 }⟩ : Request) (7 : Nat) 16 (some ⟨(⟨22, .dataSize { word with stride := 16 }⟩ : Request), 7, 8⟩)) ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by
  refine ⟨⟨trivial, { word with stride := 16 }, ⟨.value 8, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨_, _, _, used, _⟩
  cases used

theorem case_467_short_result_consumed_by_another_buffer : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in SizeofPointerInsteadOfPointee (sizeModel pointerSize environment (⟨21, .dataSize { word with stride := 16 }⟩ : Request)) () ∧ ¬ IncorrectBufferSize (allocationSize pointerSize environment (⟨21, .dataSize { word with stride := 16 }⟩ : Request) (7 : Nat) 16 (some ⟨(⟨21, .dataSize { word with stride := 16 }⟩ : Request), 8, 8⟩)) ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by
  refine ⟨⟨trivial, { word with stride := 16 }, ⟨.value 8, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨_, _, _, used, _⟩
  cases used

end VulnologyTests.Proofs.PointerAllocationSize__PointerExpressionExamples
