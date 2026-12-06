import Vulnology.CWE.DescriptorAfterClose
import Vulnology.CWE.ResourceTrace

namespace CWE.ResourceTrace

/-- A trace of one owner's descriptor slot, with opening identities supplied
by actual binding transitions. Only a completed handle close establishes 910. -/
def Record.closedHandle (fd : Nat) : Record → Bool
  | .closeHandle id completed _ => id == fd && completed
  | _ => false

abbrev descriptors (records : List Record) : FileDescriptorHistory Nat (Fin records.length) where
  history := history records
  closed fd t := (recordAt records t).closedHandle fd = true
  closeReleases := by
    intro fd t done
    change (recordAt records t).releases fd = true
    cases h : recordAt records t <;> simp_all [Record.closedHandle, Record.releases]

abbrev AfterClose (records : List Record) (fd : Nat) (now : Fin records.length) :=
  UseOfFileDescriptorAfterClose (descriptors records) fd now

instance (records : List Record) (fd : Nat) (now : Fin records.length) :
    Decidable (AfterClose records fd now) := by
  unfold AfterClose UseOfFileDescriptorAfterClose
  dsimp [descriptors, history]
  infer_instance

theorem revoked_without_close :
    let log : List Record := [.revoke 0, .useHandle 0]
    OperationAfterRelease (history log) 0 ⟨1, by decide⟩ ∧ ¬ AfterClose log 0 ⟨1, by decide⟩ := by
  constructor
  · exact ⟨True.intro, rfl, ⟨0, by decide⟩, by decide, Or.inr (Or.inr rfl)⟩
  · decide

theorem incomplete_and_distinct_closes :
    let log : List Record := [.closeHandle 0 false false, .closeHandle 1 true true, .useHandle 0]
    ¬ AfterClose log 0 ⟨2, by decide⟩ ∧ ¬ AfterClose log 1 ⟨1, by decide⟩ := by decide

end CWE.ResourceTrace
