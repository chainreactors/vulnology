import Vulnology.CWE.PointerOffset

namespace CWE

/-- Actual arithmetic on a valid base uses an offset outside the independently
intended range. Trust of the offset, a crash and a later dereference are not
additional requirements. The range can explicitly permit an end sentinel. -/
abbrev OutOfRangePointerOffset (m : PointerOffset Occurrence Pointer) (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ ∃ pointer amount stride,
    m.advances occurrence pointer amount stride ∧ m.validBase occurrence pointer ∧
    ¬ m.permitted occurrence pointer (m.target pointer amount stride)

theorem permittedPointerOffsets_exclude_823 {m : PointerOffset Occurrence Pointer} {occurrence}
    (allowed : ∀ pointer amount stride, m.advances occurrence pointer amount stride →
      m.validBase occurrence pointer → m.permitted occurrence pointer (m.target pointer amount stride)) :
    ¬ OutOfRangePointerOffset m occurrence := by
  rintro ⟨_, pointer, amount, stride, actual, valid, outside⟩
  exact outside (allowed pointer amount stride actual valid)

end CWE
