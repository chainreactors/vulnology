import Vulnology.CWE.AllocatedResourceReference
import Vulnology.CWE.ResourceTrace

namespace CWE

/-- The same acquired lifetime must have been opened as a file descriptor or
handle. Its kernel number or backing file alone cannot identify that opening. -/
def MissingReferenceToActiveFileHandle (m : ReferenceReclamation R T H)
    (opened : R → T → Prop) (r : R) (t : T) :=
  MissingReferenceToActiveAllocatedResource m r t ∧
    ∃ a, m.history.before a t ∧ m.history.acquired r a ∧ opened r a

namespace HandleReference

theorem to_771 {m : ReferenceReclamation R T H} {opened r t} (bad : MissingReferenceToActiveFileHandle m opened r t) :
    MissingReferenceToActiveAllocatedResource m r t := bad.1

theorem usable {m : ReferenceReclamation R T H} {opened r t} (path : m.reclaimable r t none) :
    ¬ MissingReferenceToActiveFileHandle m opened r t := fun bad => m.available_route r t path bad.1

open ResourceTrace
open scoped ResourceTrace

structure Window where
  generation : Nat
  opening : ResourceTrace.Record
  retained : Bool
  available : Bool
  restored : Bool

abbrev Window.records (w : Window) := [w.opening, .observe]
abbrev Window.moment (w : Window) : Fin w.records.length := ⟨1, by simp [Window.records]⟩

abbrev Window.refs (w : Window) : ReferenceReclamation Nat (Fin w.records.length) (Fin 1) where
  history := history w.records
  retentionRequired r t := r = w.generation ∧ t = w.moment
  identifies _ r := r = w.generation
  maintained _ t := t = w.moment ∧ w.retained = true
  reclaimable r t supplied := r = w.generation ∧ t = w.moment ∧ (if supplied.isSome then w.restored else w.available) = true

abbrev Window.opened (w : Window) (r : Nat) (t : Fin w.records.length) :=
  recordAt w.records t = .openHandle r

def Window.missing (w : Window) := MissingReferenceToActiveFileHandle w.refs w.opened w.generation w.moment

instance (w : Window) : Decidable w.missing := by
  dsimp [Window.missing, MissingReferenceToActiveFileHandle, MissingReferenceToActiveAllocatedResource, Window.refs,
    Window.opened, ResourceHistory.AtOrBefore, history]; infer_instance

theorem lost_opening : (Window.mk 7 (.openHandle 7) false false true).missing := by decide

theorem other_resource : let w := Window.mk 7 (.allocate 7 12) false false true
    MissingReferenceToActiveAllocatedResource w.refs w.generation w.moment ∧ ¬ w.missing := by
  dsimp [Window.missing, MissingReferenceToActiveFileHandle, MissingReferenceToActiveAllocatedResource, Window.refs,
    Window.opened, ResourceHistory.AtOrBefore, history]; decide

theorem wrong_generation : ¬ (Window.mk 8 (.openHandle 7) false false true).missing := by decide

end HandleReference
end CWE
