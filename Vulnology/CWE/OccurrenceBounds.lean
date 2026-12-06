import Vulnology.CWE.OccurrenceRule

/-! General expected multiplicities extend the shared occurrence semantics.
Arbitrary lower bounds express repeated required values or same-name arguments;
upper-bound and unsupported-slot checks reuse OccurrenceRule unchanged. -/
namespace CWE

def SyntaxOccurrence.count (uses : List SyntaxOccurrence) (slot : Nat) : Nat :=
  ((uses.filter fun use => use.slot == slot).map SyntaxOccurrence.position).eraseDups.length

structure OccurrenceBounds where
  minimum : Nat → Nat
  maximum : Nat → Nat
  coherent : ∀ slot, minimum slot ≤ maximum slot

def OccurrenceBounds.occurrenceRule (bounds : OccurrenceBounds) : OccurrenceRule where
  requiredSlots := []
  capacity := bounds.maximum
  requiredAllowed := by simp

abbrev OccurrenceBounds.Missing (bounds : OccurrenceBounds) (uses : List SyntaxOccurrence) : Prop :=
  ∃ slot, SyntaxOccurrence.count uses slot < bounds.minimum slot

abbrev OccurrenceBounds.Forbidden (bounds : OccurrenceBounds) (uses : List SyntaxOccurrence) : Prop :=
  bounds.occurrenceRule.Forbidden uses

abbrev OccurrenceBounds.Excess (bounds : OccurrenceBounds) (uses : List SyntaxOccurrence) : Prop :=
  bounds.occurrenceRule.Excess uses

abbrev OccurrenceBounds.Additional (bounds : OccurrenceBounds) (uses : List SyntaxOccurrence) : Prop :=
  bounds.occurrenceRule.Additional uses

end CWE
