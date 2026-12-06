import Vulnology.CWE.IncorrectBufferLengthObservation

namespace CWE

/-- Source identities and destination lifetimes need not have the same representation.
The operand relation records how the length was selected; equal values alone do not. -/
structure SourceSizedAccess (Request Buffer Operation Source : Type) where
  sequence : SequentialBufferAccess Request Buffer Operation
  sourceExtent : Request → Source → Nat
  distinctObjects : Source → Buffer → Prop
  usesSourceSize : Request → Operation → Source → Buffer → BufferTraversal → Prop
  admits : Request → Operation → Buffer → BufferTraversal → Nat → Prop

namespace SourceSizedAccess

def RiskAt {R B O S : Type} (m : SourceSizedAccess R B O S) (r : R) (op : O) (src : S) (dst : B)
    (t : BufferTraversal) (index : Nat) : Prop :=
  m.distinctObjects src dst ∧ m.usesSourceSize r op src dst t ∧ t.length = m.sourceExtent r src ∧
  (∃ used, m.sequence.performs r op dst t used) ∧ index < t.length ∧ m.admits r op dst t index ∧
  ¬ BufferPositionValid (m.sequence.access.extent dst) (t.position index)

end SourceSizedAccess

def BufferAccessUsingSizeOfSourceBuffer {R B O S : Type} (m : SourceSizedAccess R B O S) (r : R) : Prop :=
  m.sequence.access.inScope r ∧ ∃ op src dst t index, m.RiskAt r op src dst t index

namespace SourceSizedAccess

theorem bounded_admission {R B O S : Type} {m : SourceSizedAccess R B O S} {r : R}
    (safe : ∀ op dst t index, m.admits r op dst t index →
      BufferPositionValid (m.sequence.access.extent dst) (t.position index)) :
    ¬ BufferAccessUsingSizeOfSourceBuffer m r := by
  rintro ⟨_, op, _, dst, t, i, _, _, _, _, _, admitted, outside⟩
  exact outside (safe op dst t i admitted)

theorem to_805 {R B O S : Type} {m : SourceSizedAccess R B O S} {r : R}
    (bad : BufferAccessUsingSizeOfSourceBuffer m r)
    (realized : ∀ op src dst t i, m.RiskAt r op src dst t i →
      m.sequence.performs r op dst t i ∧ ¬ m.sequence.approvedLength r op dst t.length ∧
      ∃ approved, m.sequence.approvedLength r op dst approved ∧ approved ≤ i) :
    IncorrectBufferAccessLength m.sequence r := by
  obtain ⟨scope, op, src, dst, t, i, risk⟩ := bad
  obtain ⟨actual, wrong, approved, correction, excluded⟩ := realized op src dst t i risk
  exact ⟨scope, op, dst, t, i, approved, actual, wrong, correction, excluded, risk.2.2.2.2.2.2⟩

inductive Operand where
  | source | destination | independent
  deriving DecidableEq

structure Observation where
  target : SequentialBufferAccess.Observation
  sourceExtent : Nat
  distinctObjects : Bool
  operand : Operand
  admittedPrefix : Nat
  withinRequest : admittedPrefix ≤ target.requested

def Observation.model (o : Observation) : SourceSizedAccess Unit Unit Unit Unit where
  sequence := o.target.model
  sourceExtent _ _ := o.sourceExtent
  distinctObjects _ _ := o.distinctObjects
  usesSourceSize _ _ _ _ _ := o.operand = .source
  admits _ _ _ t index := t = o.target.traversal ∧ index < o.admittedPrefix

abbrev Observation.finding (o : Observation) := BufferAccessUsingSizeOfSourceBuffer o.model ()

def Observation.possible (o : Observation) : SequentialBufferAccess.Observation :=
  { o.target with observed := o.admittedPrefix, intended := 0, withinRequested := o.withinRequest }

theorem Observation.decision (o : Observation) : o.finding ↔
    o.distinctObjects ∧ o.operand = .source ∧ o.target.requested = o.sourceExtent ∧
      0 < o.target.observed ∧ o.possible.violated = true := by
  rw [o.possible.violated_iff, o.possible.incorrectLength_iff]
  constructor
  · rintro ⟨_, _, _, _, _, i, distinct, fromSource, size, ⟨used, rfl, actual⟩, _, ⟨_, allowed⟩, outside⟩
    exact ⟨distinct, fromSource, size, by omega, i, allowed, Nat.zero_le _, outside⟩
  · rintro ⟨distinct, fromSource, size, used, i, allowed, _, outside⟩
    exact ⟨trivial, (), (), (), o.target.traversal, i, distinct, fromSource, size, ⟨0, rfl, used⟩,
      Nat.lt_of_lt_of_le allowed o.withinRequest, ⟨rfl, allowed⟩, outside⟩

instance (o : Observation) : Decidable o.finding := decidable_of_iff _ o.decision.symm

def partialRead : Observation := ⟨⟨2, 0, 3, 1, 2, false, by decide⟩, 3, true, .source, 3, by decide⟩

theorem possible_before_actual : partialRead.finding ∧ ¬ IncorrectBufferAccessLength partialRead.target.model () :=
  ⟨by decide, fun h => by have := partialRead.target.violated_iff.mpr h; contradiction⟩

end SourceSizedAccess
end CWE
