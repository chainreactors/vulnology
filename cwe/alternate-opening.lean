namespace CWE

/-- One opening in one deployment. An operation fixes the communication
purpose. Authorization and effective access refer to this opening, including
all controls and the actual participants' capabilities. -/
structure ChannelOpening (Channel Operation Actor : Type) where
  alternate : Channel → Operation → Prop
  openedFor : Channel → Operation → Actor → Prop
  authorized : Channel → Operation → Actor → Prop
  accessible : Channel → Operation → Actor → Prop

def RaceConditionDuringAccessToAlternateChannel (s : ChannelOpening Ch Op A) (c : Ch) (f : Op) : Prop :=
  s.alternate c f ∧ (∃ recipient, s.openedFor c f recipient ∧ s.authorized c f recipient) ∧
    ∃ other, s.accessible c f other ∧ ¬ s.authorized c f other

namespace ChannelOpening

def notice (alternate opened : Bool) (recipient : String) (authorized holders : List String) :
    ChannelOpening Unit Unit String :=
  ⟨fun _ _ => alternate = true,fun _ _ who => opened = true ∧ who = recipient,
   fun _ _ who => who ∈ authorized,fun _ _ who => who ∈ holders⟩

theorem notice_iff (alternate opened recipient authorized holders) :
    RaceConditionDuringAccessToAlternateChannel (notice alternate opened recipient authorized holders) () () ↔
      alternate = true ∧ opened = true ∧ recipient ∈ authorized ∧ ∃ who ∈ holders, who ∉ authorized := by
  constructor
  · rintro ⟨alt,⟨who,⟨activated,rfl⟩,allowed⟩,exposed⟩
    exact ⟨alt,activated,allowed,exposed⟩
  · rintro ⟨alt,activated,allowed,exposed⟩
    exact ⟨alt,⟨recipient,⟨activated,rfl⟩,allowed⟩,exposed⟩

end ChannelOpening
end CWE
