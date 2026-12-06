import Vulnology.CWE.AlternateOpening
import Vulnology.CWE.RaceCWE362

namespace CWE.ChannelOpening

/-- The holder and modifying actor must refer to the opened resource in
one reachable exclusive window. Mere possession of another read handle
does not establish a concurrent change. -/
theorem to_race {Ch Op A Machine Event : Type} {s : ChannelOpening Ch Op A}
    {p : RaceWindow Machine Event Ch A} {initial : Machine} {c : Ch} {f : Op}
    (bad : RaceConditionDuringAccessToAlternateChannel s c f)
    (scope : p.synchronization.inScope c) (shared : p.synchronization.shared c)
    (required : p.synchronization.requiresExclusive c)
    (window : ∀ owner, s.openedFor c f owner → s.authorized c f owner →
      ∃ events before, TransitionSystem.Runs p.synchronization.step initial events before ∧ p.exclusiveWindow before c owner ∧
        ∀ other, s.accessible c f other → ¬ s.authorized c f other →
          ∃ event after, p.synchronization.step before event after ∧ p.concurrent before event after c owner other ∧
            p.eventActor event other ∧ p.modifies before event after c) : ConcurrentExecutionRace p initial := by
  obtain ⟨_,⟨owner,opened,allowed⟩,other,access,outside⟩ := bad
  obtain ⟨events,before,run,exclusive,change⟩ := window owner opened allowed
  obtain ⟨event,after,step,concurrent,actor,modify⟩ := change other access outside
  exact ⟨events,before,event,after,c,owner,other,run,step,scope,shared,required,exclusive,concurrent,
    fun equal => outside (equal ▸ allowed),actor,modify⟩

namespace Examples

def stationary : RaceWindow Unit Unit Bool Bool where
  synchronization := ⟨fun _ _ _ => False,fun _ => True,fun _ => True,fun _ => True,fun _ => False,
    fun _ _ _ _ => False,fun _ _ _ => False,fun _ _ _ => False,fun _ _ => False⟩
  exclusiveWindow _ _ _ := True
  concurrent _ _ _ _ _ _ := False
  eventActor _ _ := False
  modifies _ _ _ _ := False

theorem no_concurrent_change : ¬ ConcurrentExecutionRace stationary () :=
  no_modification_window_excludes_race (fun _ _ _ _ _ _ _ _ impossible => False.elim impossible)

end Examples
end CWE.ChannelOpening
