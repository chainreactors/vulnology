import Vulnology.CWE.SynchronizationModel

namespace CWE

structure RaceWindow (Machine Event Resource Actor : Type) where
  synchronization : SynchronizationProtocol Machine Event Resource Actor
  exclusiveWindow : Machine → Resource → Actor → Prop
  concurrent : Machine → Event → Machine → Resource → Actor → Actor → Prop
  eventActor : Event → Actor → Prop
  modifies : Machine → Event → Machine → Resource → Prop

/-- Attribution of a modification to this occurrence, resource and pair of actors. -/
abbrev RaceWindow.ModificationAt {Machine Event Resource Actor : Type}
    (p : RaceWindow Machine Event Resource Actor) (initial : Machine) (events : List Event)
    (before : Machine) (event : Event) (after : Machine) (resource : Resource) (owner modifier : Actor) : Prop :=
  TransitionSystem.Runs p.synchronization.step initial events before ∧
    p.synchronization.step before event after ∧ p.synchronization.inScope resource ∧
    p.synchronization.shared resource ∧ p.synchronization.requiresExclusive resource ∧
    p.exclusiveWindow before resource owner ∧ p.concurrent before event after resource owner modifier ∧
    owner ≠ modifier ∧ p.eventActor event modifier ∧ p.modifies before event after resource

/-- CWE-362: another concurrent sequence can actually modify the same shared
resource during its required temporary exclusive-access window. -/
def ConcurrentExecutionRace {Machine Event Resource Actor : Type}
    (p : RaceWindow Machine Event Resource Actor) (initial : Machine) : Prop :=
  ∃ events before event after resource owner modifier,
    p.ModificationAt initial events before event after resource owner modifier

theorem no_modification_window_excludes_race {Machine Event Resource Actor : Type}
    {p : RaceWindow Machine Event Resource Actor} {initial : Machine}
    (protectedWindow : ∀ events before event after resource owner modifier,
      TransitionSystem.Runs p.synchronization.step initial events before →
      p.synchronization.step before event after →
      p.synchronization.inScope resource → p.synchronization.shared resource →
      p.synchronization.requiresExclusive resource →
      p.exclusiveWindow before resource owner →
      p.concurrent before event after resource owner modifier → owner ≠ modifier →
      p.eventActor event modifier → ¬ p.modifies before event after resource) :
    ¬ ConcurrentExecutionRace p initial := by
  rintro ⟨events, before, event, after, resource, owner, modifier,
    run, move, scope, shared, required, opened, overlap, different, actor, modification⟩
  exact protectedWindow events before event after resource owner modifier run move scope shared required
    opened overlap different actor modification

/-- This bridge additionally requires the approved concurrency interpretation
to establish overlap in the shared synchronization contract. Taxonomy alone
does not supply that premise, and overlap alone does not prove modification. -/
theorem concurrentRace_implies_improperSynchronization {Machine Event Resource Actor : Type}
    {p : RaceWindow Machine Event Resource Actor} {initial : Machine}
    (overlap : ∀ before event after resource owner modifier,
      p.concurrent before event after resource owner modifier →
      p.synchronization.overlaps before resource owner modifier)
    (race : ConcurrentExecutionRace p initial) :
    ImproperSynchronization p.synchronization initial := by
  rcases race with ⟨events, before, event, after, resource, owner, modifier,
    run, _, scope, shared, required, _, concurrent, different, _⟩
  refine ⟨events, before, run, ?_⟩
  intro safe
  exact different (safe resource scope shared required owner modifier (overlap before event after resource owner modifier concurrent))

end CWE
