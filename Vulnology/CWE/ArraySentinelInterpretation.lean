import Vulnology.CWE.NullTermination
import Vulnology.CWE.SentinelEdit
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.CWE.ArraySentinelSource

namespace CWE.ArraySentinel

/-- The policy describes which edit is being reviewed. Its write contract is
checked against the observed bytes before a mapping can use these projections. -/
abbrev Report.edit (r : Report) (p : Policy) : SentinelEdit Unit (List Nat) (List Nat) Nat where
  edit := {
    transformation := {
      inScope := fun _ => True
      input := fun _ => r.before
      output := fun _ => r.after
      performed := fun _ b a => a = b.set r.position r.octet
      required := fun _ a => p.mustTerminate = true → endPosition a = some p.intendedLength }
    sourceMeaning := fun _ b k => b[k]? = some 0
    targetMeaning := fun _ a k => a[k]? = some 0 }
  keep := fun _ k => k ∈ p.markerSlots ∧ p.preserveSentinels = true
  forbidNew := fun _ k => k ∈ p.markerSlots ∧ p.forbidNewSentinels = true

abbrev Report.termination (r : Report) (p : Policy) : SequenceTermination Unit (List Nat) Nat where
  mustTerminate := fun _ => p.mustTerminate = true
  produced := fun _ s => s = r.after
  effectiveEnd := fun s k => endPosition s = some k
  allowedEnd := fun _ k => k = p.intendedLength

theorem termination_iff (r : Report) (p : Policy) :
    ImproperNullTermination (r.termination p) () ↔
      p.mustTerminate = true ∧ endPosition r.after ≠ some p.intendedLength := by
  simp [ImproperNullTermination, Report.termination]

private theorem affected_slot {r : Report} (write : r.after = r.before.set r.position r.octet)
    {k : Nat} (different : r.after[k]? ≠ r.before[k]?) : r.position = k := by
  by_cases eq : r.position = k
  · exact eq
  · exact False.elim (different (by rw [write, List.getElem?_set_ne eq]))

theorem removal_iff (r : Report) (p : Policy) (write : r.after = r.before.set r.position r.octet) :
    DeletionOfDataStructureSentinel (r.edit p) () ↔ (r.position ∈ p.markerSlots ∧ p.preserveSentinels = true) ∧
      r.before[r.position]? = some 0 ∧ r.after[r.position]? ≠ some 0 := by
  constructor
  · rintro ⟨_, _, k, keep, before, after⟩
    change r.before[k]? = some 0 at before
    change r.after[k]? ≠ some 0 at after
    have slot := affected_slot write (fun h => after (h.trans before))
    exact slot ▸ ⟨keep, before, after⟩
  · rintro ⟨keep, before, after⟩
    exact ⟨trivial, write, r.position, keep, before, after⟩

theorem addition_iff (r : Report) (p : Policy) (write : r.after = r.before.set r.position r.octet) :
    AdditionOfDataStructureSentinel (r.edit p) () ↔ (r.position ∈ p.markerSlots ∧ p.forbidNewSentinels = true) ∧
      r.before[r.position]? ≠ some 0 ∧ r.after[r.position]? = some 0 := by
  constructor
  · rintro ⟨_, _, k, forbid, before, after⟩
    change r.before[k]? ≠ some 0 at before
    change r.after[k]? = some 0 at after
    have slot := affected_slot write (fun h => before (h.symm.trans after))
    exact slot ▸ ⟨forbid, before, after⟩
  · rintro ⟨forbid, before, after⟩
    exact ⟨trivial, write, r.position, forbid, before, after⟩

end CWE.ArraySentinel
