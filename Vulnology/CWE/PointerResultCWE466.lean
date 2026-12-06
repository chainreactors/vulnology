import Vulnology.CWE.BufferBounds
import Vulnology.CWE.PointerResult

/-! CWE-466, Base, Draft. A function actually returns a pointer outside the
buffer/range it was expected to reference. No access or corruption is added. -/
namespace CWE

abbrev PointerReturnOutsideExpectedRange (m : PointerReturn Call Pointer Buffer) (call : Call) : Prop :=
  m.inScope call ∧ ∃ pointer,
    m.returnsPointer call pointer ∧ ¬ m.withinExpectedBuffer (m.expectedBuffer call) pointer

theorem expectedPointerReturns_exclude_466 {m : PointerReturn Call Pointer Buffer} {call}
    (expected : ∀ pointer, m.returnsPointer call pointer →
      m.withinExpectedBuffer (m.expectedBuffer call) pointer) :
    ¬ PointerReturnOutsideExpectedRange m call := by
  rintro ⟨_, pointer, returned, outside⟩
  exact outside (expected pointer returned)

end CWE
