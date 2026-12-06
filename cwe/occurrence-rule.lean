/-! Grammar slots and distinct actual occurrence positions. A required slot
must permit an occurrence. Missing syntax has no fabricated token; extra syntax
includes forbidden slots and counts beyond capacity, never repeated evidence of
one physical event. Actual slot and position attribution belongs to the parser. -/
namespace CWE

structure SyntaxOccurrence where
  slot : Nat
  position : Nat
  deriving DecidableEq

structure OccurrenceRule where
  requiredSlots : List Nat
  capacity : Nat → Nat
  requiredAllowed : ∀ slot ∈ requiredSlots, 0 < capacity slot

abbrev OccurrenceRule.Missing (rule : OccurrenceRule) (uses : List SyntaxOccurrence) : Prop :=
  ∃ slot ∈ rule.requiredSlots, ∀ use ∈ uses, use.slot ≠ slot

abbrev OccurrenceRule.Forbidden (rule : OccurrenceRule) (uses : List SyntaxOccurrence) : Prop :=
  ∃ use ∈ uses, rule.capacity use.slot = 0

abbrev OccurrenceRule.Excess (rule : OccurrenceRule) (uses : List SyntaxOccurrence) : Prop :=
  ∃ slot, 0 < rule.capacity slot ∧
    let instances := uses.filter fun use => use.slot == slot
    rule.capacity slot < (instances.map SyntaxOccurrence.position).eraseDups.length

abbrev OccurrenceRule.Additional (rule : OccurrenceRule) (uses : List SyntaxOccurrence) : Prop :=
  rule.Forbidden uses ∨ rule.Excess uses

end CWE
