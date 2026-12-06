import Vulnology.CWE.NulRepresentation
import Vulnology.CWE.InteractionWeaknesses

namespace CWE.NulRepresentation

/-- Sending the expected length to a distinct peer is an independently observed
action. The integration contract requires any sent length to describe that peer's actual state. -/
def Assessment.peerModel (a : Assessment) (sent : Bool) (conforms : String → Prop) : InterpretingInteraction Unit String (Option Nat) Unit (Option Nat) where
  inScope _ := a.transferred = true
  integrates _ left right := left = a.sender.1 ∧ right = a.receiver.1
  independentlyCorrect _ := conforms
  produces _ _ _ behavior := sent = true ∧ behavior = a.intended
  correct _ _ _ behavior := behavior = a.actual
  interprets _ entity _ meaning :=
    (entity = a.sender.1 ∧ meaning = a.intended) ∨ (entity = a.receiver.1 ∧ meaning = a.actual)
  actsOnPerception _ left right _ perceived actual behavior :=
    left = a.sender.1 ∧ right = a.receiver.1 ∧ perceived = a.intended ∧ actual = a.actual ∧ behavior = perceived ∧ sent = true

theorem to_436 {a : Assessment} (h : NullByteInteractionError a.model ())
    (distinct : a.sender.1 ≠ a.receiver.1) {sent : Bool} (acted : sent = true) (conforms : String → Prop) :
    InterpretationConflict (a.peerModel sent conforms) () := by
  obtain ⟨crossed,_,different,_,_⟩ := a.defect_iff.mp h
  exact ⟨crossed,a.sender.1,a.receiver.1,(),a.intended,a.actual,a.intended,distinct,⟨rfl,rfl⟩,
    Or.inl ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩,Ne.symm different,⟨acted,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,acted⟩,Ne.symm different⟩

theorem no_peer_action (conforms : String → Prop) : NullByteInteractionError changed.model () ∧ ¬ InterpretationConflict (changed.peerModel false conforms) () :=
  ⟨by decide,no_perception_based_action_excludes_436 (fun _ _ _ _ _ _ action => by cases action.2.2.2.2.2)⟩

end CWE.NulRepresentation
