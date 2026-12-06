import Vulnology.CWE.RaceCWE362
import Vulnology.CWE.RaceCWE366
import Vulnology.CWE.SynchronizationInterpretation

/-! This interpretation reuses the original synchronization interpreter,
including its step function, scheduling, errors, partial state and audit.
The approved finite resource operation is increment-by-one: a snapshot write
is valid only when its saved input still equals the current resource value.
This is logical operation validity, not a claim of native C/C++ undefined
behavior. Actors in this closed interpretation are actual execution threads. -/
namespace CWE.RaceSynchronization

open SynchronizationRuntime

abbrev synchronization (mode : Mode) (task : Task) :=
  SynchronizationInterpretation.protocol (step mode) task

def writes (mode : Mode) (task : Task) (state : Machine) (actor : Actor) (resource : Resource) : Prop :=
  (instruction mode actor (task.target actor) (state.thread actor).phase).map Instruction.operation =
    some (.write resource)

instance (mode task state actor resource) : Decidable (writes mode task state actor resource) := by
  unfold writes
  infer_instance

abbrev raceWindow (mode : Mode) (task : Task) : RaceWindow Machine Actor Resource Actor where
  synchronization := synchronization mode task
  exclusiveWindow := fun state resource actor => (state.thread actor).active = some resource
  concurrent := fun before _ _ resource owner modifier =>
    (synchronization mode task).overlaps before resource owner modifier ∧
    (before.thread owner).active = some resource ∧ (before.thread modifier).active = some resource
  eventActor := fun event actor => event = actor
  modifies := fun before actor after resource =>
    (step mode task actor before).1 = .advanced ∧ writes mode task before actor resource ∧
    after.cells.read resource ≠ before.cells.read resource

abbrev threadUse (mode : Mode) (task : Task) : ThreadResourceUse Machine Actor Resource Actor where
  step := Step mode task
  inScope := fun _ => True
  isThread := fun _ => True
  simultaneous := fun state resource first second =>
    task.enabled first = true ∧ task.enabled second = true ∧
    task.target first = resource ∧ task.target second = resource ∧
    (state.thread first).active = some resource ∧ (state.thread second).active = some resource ∧
    state.conflicts.at resource = true
  uses := fun before event _ resource actor =>
    event = actor ∧ (before.thread actor).active = some resource ∧
    writes mode task before actor resource ∧ (step mode task event before).1 = .advanced
  validUse := fun before _ resource actor => (before.thread actor).snapshot = before.cells.read resource

theorem execution_modification_window {mode task cells schedule actor resource owner}
    (shared : task.shared resource) (required : task.required resource = true)
    (opened : ((execute mode task schedule (initial cells)).thread owner).active = some resource)
    (concurrent : (raceWindow mode task).concurrent (execute mode task schedule (initial cells)) actor
      (step mode task actor (execute mode task schedule (initial cells))).2 resource owner actor)
    (different : owner ≠ actor)
    (modified : (raceWindow mode task).modifies (execute mode task schedule (initial cells)) actor
      (step mode task actor (execute mode task schedule (initial cells))).2 resource) :
    ConcurrentExecutionRace (raceWindow mode task) (initial cells) :=
  ⟨schedule, _, actor, _, resource, owner, actor, execute_runs _ _ _ _, rfl, trivial,
    shared, required, opened, concurrent, different, rfl, modified⟩

theorem execution_invalid_thread_use {mode task cells schedule first second resource}
    (different : first ≠ second)
    (simultaneous : (threadUse mode task).simultaneous (execute mode task schedule (initial cells)) resource first second)
    (use : (threadUse mode task).uses (execute mode task schedule (initial cells)) first
      (step mode task first (execute mode task schedule (initial cells))).2 resource first)
    (invalid : ¬ (threadUse mode task).validUse (execute mode task schedule (initial cells)) first resource first) :
    ThreadExecutionRace (threadUse mode task) (initial cells) :=
  ⟨schedule, _, first, _, resource, first, second, execute_runs _ _ _ _, rfl, trivial,
    trivial, trivial, different, simultaneous, use, invalid⟩

theorem synchronization_exclusion_excludes_race {mode task cells}
    (safe : ¬ ImproperSynchronization (synchronization mode task) (initial cells)) :
    ¬ ConcurrentExecutionRace (raceWindow mode task) (initial cells) := by
  intro race
  exact safe (concurrentRace_implies_improperSynchronization (p := raceWindow mode task)
    (fun _ _ _ _ _ _ overlap => overlap.1) race)

theorem no_conflicts_excludes_threadRace {mode task cells}
    (clean : ∀ schedule final, TransitionSystem.Runs (Step mode task) (initial cells) schedule final →
      ∀ resource, final.conflicts.at resource = false) :
    ¬ ThreadExecutionRace (threadUse mode task) (initial cells) := by
  rintro ⟨schedule, before, _, _, resource, first, second, run, _, _, _, _, _, simultaneous, _⟩
  have impossible := simultaneous.2.2.2.2.2.2
  rw [clean schedule before run resource] at impossible
  cases impossible

theorem reference_excludes_both (task cells) :
    ¬ ConcurrentExecutionRace (raceWindow .reference task) (initial cells) ∧
    ¬ ThreadExecutionRace (threadUse .reference task) (initial cells) := by
  refine ⟨synchronization_exclusion_excludes_race (SynchronizationInterpretation.reference_no_662 task cells), ?_⟩
  apply no_conflicts_excludes_threadRace
  intro schedule final run resource
  exact (SynchronizationInterpretation.reference_coordinated (reference_all_runs run) resource).1

theorem atomic_excludes_both (task cells) :
    ¬ ConcurrentExecutionRace (raceWindow .atomic task) (initial cells) ∧
    ¬ ThreadExecutionRace (threadUse .atomic task) (initial cells) := by
  refine ⟨synchronization_exclusion_excludes_race (SynchronizationInterpretation.atomic_all_weaknesses_excluded task cells).1, ?_⟩
  apply no_conflicts_excludes_threadRace
  intro schedule final run resource
  exact (SynchronizationInterpretation.reference_coordinated
    (SynchronizationInterpretation.atomic_shape_runs run) resource).1

theorem no_shared_resource_excludes_race {mode task cells}
    (independent : ∀ resource, ¬ task.shared resource) :
    ¬ ConcurrentExecutionRace (raceWindow mode task) (initial cells) :=
  synchronization_exclusion_excludes_race
    (SynchronizationInterpretation.no_shared_resources (step mode) task cells independent).1

theorem no_exclusive_requirement_excludes_race {mode task cells}
    (ordinary : ∀ resource, task.required resource = false) :
    ¬ ConcurrentExecutionRace (raceWindow mode task) (initial cells) :=
  synchronization_exclusion_excludes_race
    (SynchronizationInterpretation.no_coordination_requirement (step mode) task cells ordinary).1

end CWE.RaceSynchronization
