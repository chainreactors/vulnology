import Vulnology.CWE.SessionDataBoundary
import Vulnology.CWE.ControlSphereModel

namespace CWE.SessionDataBoundary

structure Audience (O S D G A : Type) where
  sphere : S → G
  actor : S → A
  accessible : O → S → D → SessionDisposition → Prop
  intended : O → G → A → D → SessionDisposition → Option Bool

def Audience.exposure (a : Audience O S D G A) (m : SessionDataBoundary O S D) :
    ControlSphereExposure O G A D SessionDisposition where
  provided o g actor data k := ∃ session, a.sphere session = g ∧ a.actor session = actor ∧
    m.completed o session data k ∧ a.accessible o session data k
  intended := a.intended

/-- A product can use session data internally. Lift a cross-session disposition
only where it actually affords actor access, under an independent sphere policy. -/
theorem to_sphere {m : SessionDataBoundary O S D} (audience : Audience O S D G A) {o : O}
    (access : ∀ a b d k, m.selected o a b d → m.completed o b d k → audience.accessible o b d k)
    (denied : ∀ a b d k, a ≠ b → m.separate o a b d k →
      audience.intended o (audience.sphere b) (audience.actor b) d k = some false)
    (bad : ExposureOfDataElementToWrongSession m o) : ExposureOfResourceToWrongSphere (audience.exposure m) o := by
  obtain ⟨a,b,d,k,different,policy,selected,done⟩ := bad
  exact ⟨audience.sphere b,audience.actor b,d,k,⟨b,rfl,rfl,done,access a b d k selected done⟩,
    denied a b d k different policy⟩

/-- One observation distinguishes private and intentionally shared session
data, and a selection that completed from one that was discarded. -/
def transfer (protect : Bool) (finished : Option SessionDisposition) : SessionDataBoundary Unit Bool Unit where
  separate _ _ _ _ _ := protect = true
  selected _ owner recipient _ := owner = false ∧ recipient = true
  completed _ recipient _ k := recipient = true ∧ finished = some k

theorem transfer_iff (protect : Bool) (finished : Option SessionDisposition) :
    ExposureOfDataElementToWrongSession (transfer protect finished) () ↔ protect = true ∧ finished.isSome := by
  constructor
  · rintro ⟨a,b,d,k,_,h,_,⟨_,done⟩⟩
    exact ⟨h,by rw [done]; rfl⟩
  · rintro ⟨h,observed⟩
    cases finished with
    | none => contradiction
    | some k => exact ⟨false,true,(),k,Bool.false_ne_true,h,⟨rfl,rfl⟩,rfl,rfl⟩

def oneActor : ControlSphereExposure Unit Unit Unit Unit SessionDisposition where
  provided _ _ _ _ _ := True
  intended _ _ _ _ _ := some true

theorem same_actor_boundary : ExposureOfDataElementToWrongSession (transfer true (some .used)) () ∧
    ¬ ExposureOfResourceToWrongSphere oneActor () :=
  ⟨(transfer_iff _ _).2 ⟨rfl,rfl⟩, approved_actual_provision_excludes_668 (fun _ _ _ _ _ => rfl)⟩

end CWE.SessionDataBoundary
