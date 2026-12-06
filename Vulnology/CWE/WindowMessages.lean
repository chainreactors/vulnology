import Vulnology.CWE.EventLocationTrust

namespace CWE.WindowMessages

/-- `trust.location` is the product's window and its message queue. The window
belongs to a process running with elevated privileges; `lowerPrivileged`
identifies senders below that level. -/
structure Model (E L S : Type) where
  trust : EventLocationTrust E L S
  windowMessage : E → Prop
  elevated : Prop
  lowerPrivileged : S → Prop

variable {E L S : Type}

abbrev _root_.CWE.UnprotectedWindowsMessagingChannel (m : Model E L S) : Prop :=
  m.elevated ∧ ∃ e s, m.windowMessage e ∧ m.trust.locationGrantsControl e (m.trust.location e) ∧
    m.lowerPrivileged s ∧ m.trust.exposed e s

theorem to_360 {m : Model E L S} (h : UnprotectedWindowsMessagingChannel m) : ∃ e, TrustOfSystemEventData m.trust e :=
  let ⟨_,e,s,_,grants,_,exposed⟩ := h
  ⟨e,grants,s,exposed⟩

/-- A lower-privileged sender is never a valid message source. `verified`
means the product's check rejects that sender's message. -/
structure Sample where
  elevated : Bool
  window : Bool
  grants : Bool
  lowerMayPresent : Bool
  verified : Bool

def Sample.model (s : Sample) : Model Unit Unit Unit where
  trust := {
    origin := ⟨⟨fun _ => True,fun _ => True,fun _ => True,fun _ => some !s.verified⟩,fun _ => (),fun _ _ => False⟩
    location := fun _ => ()
    mayPresent := fun _ _ _ => s.lowerMayPresent = true
    locationGrantsControl := fun _ _ => s.grants = true }
  windowMessage _ := s.window = true
  elevated := s.elevated = true
  lowerPrivileged _ := True

abbrev Sample.finding (s : Sample) := UnprotectedWindowsMessagingChannel s.model

theorem Sample.finding_iff (s : Sample) : s.finding ↔ s.elevated = true ∧ s.window = true ∧ s.grants = true ∧
    s.lowerMayPresent = true ∧ s.verified = false := by
  obtain ⟨elevated,window,grants,present,verified⟩ := s
  cases elevated <;> cases window <;> cases grants <;> cases present <;> cases verified <;>
    simp [Sample.finding,UnprotectedWindowsMessagingChannel,EventLocationTrust.exposed,Decision.Sound,
      OriginValidation.validation,InputValidation.Applies,Sample.model]

instance (s : Sample) : Decidable s.finding := decidable_of_iff _ s.finding_iff.symm

def ordinaryProcess : Sample := ⟨false,true,true,true,false⟩

theorem ordinary_process : TrustOfSystemEventData ordinaryProcess.model.trust () ∧ ¬ ordinaryProcess.finding := by
  refine ⟨⟨rfl,(),rfl,rfl,⟨trivial,trivial,trivial⟩,fun h => h,?_⟩,by decide⟩
  rintro ⟨decision,checked,accepted⟩
  cases Option.some.inj checked
  exact accepted rfl

end CWE.WindowMessages
