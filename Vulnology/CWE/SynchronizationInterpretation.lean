import Vulnology.CWE.SynchronizationInvariants

/-! The interpretations use one fixed executable step function and task.
History moments are actual closed-interpreter ticks. Their order is justified
by execution, never by sorting external log labels. Mutex lifetimes are fixed
within this language; expiry/revocation are not supported primitives. -/
namespace CWE.SynchronizationInterpretation

open SynchronizationRuntime
abbrev StepOperation := Task → Actor → Machine → Status × Machine

abbrev lockUnexpected (thread : Thread) : Prop :=
  thread.lockFailure = true ∨
  (∃ resource, thread.active = some resource ∧ thread.held ≠ some (requiredLock resource)) ∨
  (thread.held.isSome = true ∧ thread.active = none) ∨
  (thread.phase = .ended ∧ thread.held.isSome = true)

def coordinated (task : Task) (state : Machine) (resource : Resource) : Prop :=
  state.conflicts.at resource = false ∧
    ∀ actor, task.target actor = resource → ¬ lockUnexpected (state.thread actor)

abbrev protocol (operation : StepOperation) (task : Task) :
    SynchronizationProtocol Machine Actor Resource Actor where
  step := fun before actor after => after = (operation task actor before).2
  inScope := fun _ => True
  shared := task.shared
  requiresExclusive := fun resource => task.required resource = true
  requiresCoordination := fun resource => task.required resource = true
  overlaps := fun state resource a b => a ≠ b ∧ state.conflicts.at resource = true
  used := fun state resource actor => task.enabled actor = true ∧ task.target actor = resource ∧
    (state.thread actor).used = true
  attempted := fun state resource actor => task.target actor = resource ∧ (state.thread actor).attempted = true
  coordinated := coordinated task

def lockCall (record : Record) (lock : Lock) : Prop :=
  match record.operation with
  | some (.enterLocked actual _) | some (.leaveUnlock _ actual) | some (.unlock actual) => actual = lock
  | _ => False
instance (record lock) : Decidable (lockCall record lock) := by
  unfold lockCall
  split <;> infer_instance

abbrev history (state : Machine) : ResourceHistory Lock Nat where
  before := Nat.lt
  irreflexive := Nat.lt_irrefl
  transitive := Nat.lt_trans
  inScope := fun _ _ => True
  acquired := fun lock moment => ∃ record ∈ state.trace, record.tick = moment ∧ record.acquired = some lock
  released := fun lock moment => ∃ record ∈ state.trace, record.tick = moment ∧ record.released = some lock
  lifetimeEnded := fun _ _ => False
  expired := fun _ _ => False
  revoked := fun _ _ => False
  operates := fun lock moment => ∃ record ∈ state.trace, record.tick = moment ∧ lockCall record lock

abbrev locking (operation : StepOperation) (task : Task) : LockingDiscipline Machine Actor Lock Actor where
  step := fun before actor after => after = (operation task actor before).2
  inScope := fun _ => True
  involved := fun state lock actor => ∃ record ∈ state.trace, record.actor = actor ∧
    ((history state).acquired lock record.tick ∧ record.acquired = some lock ∨ lockCall record lock)
  controlled := fun state _ actor => ¬ lockUnexpected (state.thread actor)
  unexpected := fun state _ actor => lockUnexpected (state.thread actor)

theorem reference_lock_correct {resource thread} (good : ReferenceThread resource thread) :
    ¬ lockUnexpected thread := by
  rcases good with ⟨notEarly, activity, held, noFailure, _⟩
  cases phase : thread.phase <;> simp_all [lockUnexpected]

theorem reference_coordinated {task state} (good : ReferenceInvariant task state) (resource) :
    coordinated task state resource := by
  rcases good with ⟨firstGood, secondGood, primary, secondary⟩
  refine ⟨?_, ?_⟩
  · cases resource <;> assumption
  · intro actor _
    cases actor with
    | first => exact reference_lock_correct firstGood
    | second => exact reference_lock_correct secondGood

theorem reference_no_662 (task cells) :
    ¬ ImproperSynchronization (protocol (step .reference) task) (initial cells) := by
  rintro ⟨schedule, final, run, violation⟩
  have good := reference_all_runs run
  apply violation
  intro resource _ _ _ a b overlap
  have clean := (reference_coordinated good resource).1
  have impossible : final.conflicts.at resource = true := overlap.2
  rw [clean] at impossible
  cases impossible

theorem reference_no_820 (task cells) :
    ¬ MissingSynchronization (protocol (step .reference) task) (initial cells) := by
  apply coordinatedAccessAttempted_excludes_missingSynchronization
  intro schedule final run resource actor used
  have good := reference_all_runs run
  refine ⟨used.2.1, ?_⟩
  cases actor with
  | first => exact good.1.2.2.2.2 used.2.2
  | second => exact good.2.1.2.2.2.2 used.2.2

theorem reference_no_821 (task cells) :
    ¬ IncorrectSynchronization (protocol (step .reference) task) (initial cells) := by
  apply allSchedulesCoordinated_excludes_incorrectSynchronization
  intro resource _ _ _ schedule final run
  exact reference_coordinated (reference_all_runs run) resource

theorem reference_no_667 (task cells) :
    ¬ ImproperLocking (locking (step .reference) task) (initial cells) := by
  apply lockContractEnforced_excludes_improperLocking
  intro schedule final run lock actor _ _
  have good := reference_all_runs run
  cases actor with
  | first => exact reference_lock_correct good.1
  | second => exact reference_lock_correct good.2.1

theorem atomic_shape_runs {task cells schedule final}
    (run : TransitionSystem.Runs (Step .atomic task) (initial cells) schedule final) :
    ReferenceInvariant task final := by
  have good := atomic_all_runs run
  exact ⟨atomic_reference_shape good.1 _, atomic_reference_shape good.2.1 _, good.2.2⟩

theorem atomic_all_weaknesses_excluded (task cells) :
    ¬ ImproperSynchronization (protocol (step .atomic) task) (initial cells) ∧
    ¬ ImproperLocking (locking (step .atomic) task) (initial cells) ∧
    ¬ MissingSynchronization (protocol (step .atomic) task) (initial cells) ∧
    ¬ IncorrectSynchronization (protocol (step .atomic) task) (initial cells) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨schedule, final, run, violation⟩
    apply violation
    intro resource _ _ _ a b overlap
    have clean := (reference_coordinated (atomic_shape_runs run) resource).1
    have impossible : final.conflicts.at resource = true := overlap.2
    rw [clean] at impossible
    cases impossible
  · apply lockContractEnforced_excludes_improperLocking
    intro schedule final run lock actor _ _
    have good := atomic_shape_runs run
    cases actor with
    | first => exact reference_lock_correct good.1
    | second => exact reference_lock_correct good.2.1
  · apply coordinatedAccessAttempted_excludes_missingSynchronization
    intro schedule final run resource actor used
    have good := atomic_shape_runs run
    refine ⟨used.2.1, ?_⟩
    cases actor with
    | first => exact good.1.2.2.2.2 used.2.2
    | second => exact good.2.1.2.2.2.2 used.2.2
  · apply allSchedulesCoordinated_excludes_incorrectSynchronization
    intro resource _ _ _ schedule final run
    exact reference_coordinated (atomic_shape_runs run) resource

theorem execution_conflict {mode task cells schedule resource}
    (shared : task.shared resource) (required : task.required resource = true)
    (conflict : (execute mode task schedule (initial cells)).conflicts.at resource = true) :
    ImproperSynchronization (protocol (step mode) task) (initial cells) := by
  refine ⟨schedule, execute mode task schedule (initial cells), execute_runs _ _ _ _, ?_⟩
  intro safe
  have same := safe resource trivial shared required .first .second ⟨by decide, conflict⟩
  cases same

theorem execution_lock_failure {mode task cells schedule lock actor}
    (involved : (locking (step mode) task).involved (execute mode task schedule (initial cells)) lock actor)
    (bad : lockUnexpected ((execute mode task schedule (initial cells)).thread actor)) :
    ImproperLocking (locking (step mode) task) (initial cells) :=
  ⟨schedule, execute mode task schedule (initial cells), execute_runs _ _ _ _,
    lock, actor, trivial, involved, fun controlled => controlled bad, bad⟩

theorem no_shared_resources (operation : StepOperation) (task : Task) (cells : Cells)
    (independent : ∀ resource, ¬ task.shared resource) :
    ¬ ImproperSynchronization (protocol operation task) (initial cells) ∧
    ¬ MissingSynchronization (protocol operation task) (initial cells) ∧
    ¬ IncorrectSynchronization (protocol operation task) (initial cells) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, final, _, violation⟩
    exact violation (fun resource _ shared _ => False.elim (independent resource shared))
  · rintro ⟨_, _, _, resource, _, _, shared, _⟩
    exact independent resource shared
  · rintro ⟨_, _, _, resource, _, _, shared, _⟩
    exact independent resource shared

theorem no_coordination_requirement (operation : StepOperation) (task : Task) (cells : Cells)
    (ordinary : ∀ resource, task.required resource = false) :
    ¬ ImproperSynchronization (protocol operation task) (initial cells) ∧
    ¬ MissingSynchronization (protocol operation task) (initial cells) ∧
    ¬ IncorrectSynchronization (protocol operation task) (initial cells) := by
  have absent : ∀ resource, ¬ task.required resource = true := by intro resource; rw [ordinary resource]; decide
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, final, _, violation⟩
    exact violation (fun resource _ _ required => False.elim (absent resource required))
  · rintro ⟨_, _, _, resource, _, _, _, required, _⟩
    exact absent resource required
  · rintro ⟨_, _, _, resource, _, _, _, required, _⟩
    exact absent resource required

end CWE.SynchronizationInterpretation
