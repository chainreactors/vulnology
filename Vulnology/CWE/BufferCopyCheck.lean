import Vulnology.CWE.BufferAccessRules
import Vulnology.CWE.InputValidationProperties

namespace CWE

/-- A request identifies one copy occurrence and the two buffer lifetimes.
The check tests input size against the intended output extent before the
copy. A fully reviewed path can establish absence; an incomplete path cannot.
A comparison can run and then be ignored. -/
structure BufferCopyCheck (Request Buffer : Type) where
  access : BufferAccess Request Buffer
  source : Request → Buffer
  destination : Request → Buffer
  copies : Request → Prop
  check : Request → Option Bool
  guards : Request → Prop
  copiedWrite : Request → Int → Prop
  actualWrite : ∀ r offset, copiedWrite r offset → access.writes r (destination r) offset

namespace BufferCopyCheck

def verified (m : BufferCopyCheck R B) (r : R) : Prop :=
  m.check r = some true ∧ m.guards r ∧ m.access.extent (m.source r) < m.access.extent (m.destination r)

end BufferCopyCheck

def BufferCopyWithoutCheckingSizeOfInput (m : BufferCopyCheck R B) (r : R) : Prop :=
  m.access.inScope r ∧ m.copies r ∧ ¬ m.verified r

namespace BufferCopyCheck

/-- Mapping guidance additionally requires an attributable write past the end
and no input-size check. A read, underwrite or unrelated write cannot suffice. -/
def mapped (m : BufferCopyCheck R B) (r : R) : Prop :=
  BufferCopyWithoutCheckingSizeOfInput m r ∧ m.check r = none ∧
  ∃ offset, m.copiedWrite r offset ∧ (m.access.extent (m.destination r) : Int) ≤ offset

theorem checked_path {m : BufferCopyCheck R B} {r} (guarded : m.copies r → m.verified r) :
    ¬ BufferCopyWithoutCheckingSizeOfInput m r :=
  fun ⟨_, copied, absent⟩ => absent (guarded copied)

theorem to_out_of_bounds_write {m : BufferCopyCheck R B} {r} (bad : m.mapped r) :
    OutOfBoundsWrite m.access r := by
  obtain ⟨description, _, offset, written, past⟩ := bad
  refine ⟨description.1, m.destination r, offset, m.actualWrite _ _ written, ?_⟩
  intro valid
  have below := valid.2
  omega

theorem to_improper_bounds {m : BufferCopyCheck R B} {r} (bad : m.mapped r) :
    ImproperBufferBounds m.access r :=
  outOfBoundsWrite_implies_improperBufferBounds (to_out_of_bounds_write bad)

def validation (m : BufferCopyCheck R B) (required : R → Prop) : InputValidation R where
  site := ⟨m.access.inScope, m.copies, required, m.check⟩
  property r := m.access.extent (m.source r) < m.access.extent (m.destination r)

theorem to_input_validation {m : BufferCopyCheck R B} {r} {required : R → Prop}
    (bad : m.mapped r) (duty : required r) : ImproperInputValidation (m.validation required) r := by
  refine ⟨⟨bad.1.1, bad.1.2.1, duty⟩, ?_⟩
  change ¬ Decision.Correct _ (m.check r)
  rw [bad.2.1]
  exact Decision.absent_not_correct _

theorem no_validation_duty {m : BufferCopyCheck R B} {r} {required : R → Prop} (outside : ¬ required r) :
    ¬ ImproperInputValidation (m.validation required) r :=
  fun bad => outside bad.1.2.2

inductive Side where | input | output
  deriving DecidableEq

/-- Write evidence concerns only the selected transfer and can include a
required terminator. The two access relations are independent of the lengths. -/
def observation (input output : Nat) (copied : Prop) (decision : Option Bool)
    (guarded : Prop) (reads writes : Int → Prop) : BufferCopyCheck Unit Side where
  access := ⟨fun _ => True, fun | .input => input | .output => output,
    fun _ side i => side = .input ∧ reads i, fun _ side i => side = .output ∧ writes i⟩
  source _ := .input
  destination _ := .output
  copies _ := copied
  check _ := decision
  guards _ := guarded
  copiedWrite _ := writes
  actualWrite _ _ h := ⟨rfl, h⟩

theorem observation_iff (input output : Nat) (copied : Prop) (decision : Option Bool)
    (guarded : Prop) (reads writes : Int → Prop) :
    BufferCopyWithoutCheckingSizeOfInput (observation input output copied decision guarded reads writes) () ↔
      copied ∧ ¬ (decision = some true ∧ guarded ∧ input < output) := by
  simp [BufferCopyWithoutCheckingSizeOfInput, observation, verified]

theorem mapped_iff (input output : Nat) (copied : Prop) (decision : Option Bool)
    (guarded : Prop) (reads writes : Int → Prop) :
    (observation input output copied decision guarded reads writes).mapped () ↔
      copied ∧ decision = none ∧ ∃ i, writes i ∧ (output : Int) ≤ i := by
  constructor
  · exact fun ⟨h, noCheck, written⟩ => ⟨h.2.1, noCheck, written⟩
  · rintro ⟨occurred, rfl, written⟩
    exact ⟨⟨trivial, occurred, fun h => Option.noConfusion h.1⟩, rfl, written⟩

end BufferCopyCheck
end CWE
