import Vulnology.CWE.ResourceLifetime
import Vulnology.CWE.EntityRelianceCore

namespace CWE

/-- Object identities refer to variables in one activation. Two lifetimes can
occupy the same numeric address. Only returning an address into the callee's own
activation establishes this source defect. A caller need never use the result. -/
structure FrameReturn (Frame Object Pointer : Type) where
  returns : Frame → Pointer → Prop
  pointsInto : Pointer → Object → Prop
  stackVariable : Frame → Object → Prop

def ReturnOfStackVariableAddress (m : FrameReturn F O P) (frame : F) : Prop :=
  ∃ pointer object, m.returns frame pointer ∧ m.pointsInto pointer object ∧ m.stackVariable frame object

namespace FrameReturn

theorem expires_at_exit {m : FrameReturn F O P} {frame : F} {history : ResourceHistory O T} {exit : T}
    (bad : ReturnOfStackVariableAddress m frame)
    (ends : ∀ object, m.stackVariable frame object → history.lifetimeEnded object exit) :
    ∃ pointer object, m.returns frame pointer ∧ m.pointsInto pointer object ∧ history.lifetimeEnded object exit := by
  obtain ⟨p,o,returned,points,localObject⟩ := bad
  exact ⟨p,o,returned,points,ends o localObject⟩

theorem to_unguaranteed {m : FrameReturn F O P} {frame : F}
    {c : EntityReliance F O U E P Q} {usage : U} {env : E} {survives : Q}
    (bad : ReturnOfStackVariableAddress m frame) (scope : c.inScope frame)
    (consume : ∀ p o, m.returns frame p → m.pointsInto p o → m.stackVariable frame o → c.uses frame o usage env p)
    (relies : ∀ p o, c.uses frame o usage env p → c.relies frame o usage env p survives)
    (expires : ∀ o, m.stackVariable frame o → ¬ c.guaranteed o usage env survives) :
    RelianceOnUnguaranteedBehavior c frame := by
  obtain ⟨p,o,returned,points,stack⟩ := bad
  have used := consume p o returned points stack
  exact ⟨scope,o,usage,env,p,survives,used,relies p o used,expires o stack⟩

inductive Origin where | addressOfLocal (stack : Bool) | incomingValue | nullValue
  deriving DecidableEq

/-- The selected function has just one scalar local whose address can escape.
Forwarding the incoming pointer value does not take the address of its slot. -/
def Origin.model (s : Origin) : FrameReturn Unit Bool Origin where
  returns _ p := p = s
  pointsInto p stack := p = .addressOfLocal stack
  stackVariable _ stack := stack = true

theorem Origin.iff (s : Origin) : ReturnOfStackVariableAddress s.model () ↔ s = .addressOfLocal true := by
  constructor
  · rintro ⟨_,_,rfl,points,rfl⟩
    exact points
  · rintro rfl
    exact ⟨.addressOfLocal true,true,rfl,rfl,rfl⟩

instance (s : Origin) : Decidable (ReturnOfStackVariableAddress s.model ()) :=
  decidable_of_iff _ s.iff.symm

def ignored : EntityReliance Unit Unit Unit Unit Origin Unit :=
  ⟨fun _ => True, fun _ _ _ _ _ => False, fun _ _ _ _ _ _ => False, fun _ _ _ _ => False⟩

theorem without_reliance : ReturnOfStackVariableAddress (Origin.addressOfLocal true).model () ∧
    ¬ RelianceOnUnguaranteedBehavior ignored () := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_,_,_,_,_,_,used,_,_⟩
  exact used

end FrameReturn
end CWE
