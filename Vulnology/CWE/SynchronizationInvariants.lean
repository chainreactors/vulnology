import Vulnology.CWE.SynchronizationModel
import Vulnology.CWE.SynchronizationProtocol

/-! Execution invariants for every finite schedule of the reference program.
The proof follows real acquire/open/write/close/release operations; it does not
infer correctness from a particular conflict-free schedule. -/
namespace CWE.SynchronizationRuntime

def ReferenceThread (resource : Resource) (thread : Thread) : Prop :=
  thread.phase ≠ .releasedEarly ∧
  thread.active = (if thread.phase = .inside ∨ thread.phase = .written then some resource else none) ∧
  thread.held = (if thread.phase = .inside ∨ thread.phase = .written then some (requiredLock resource) else none) ∧
  thread.lockFailure = false ∧ (thread.used = true → thread.attempted = true)

theorem reference_fresh (resource) : ReferenceThread resource fresh := by simp [ReferenceThread]

theorem reference_active_held {target resource thread}
    (good : ReferenceThread target thread) (active : thread.active = some resource) :
    thread.held = some (requiredLock resource) := by
  rcases good with ⟨_, activity, held, _, _⟩
  split at activity
  · have same : target = resource := Option.some.inj (activity.symm.trans active)
    simpa only [same, if_pos (by assumption : thread.phase = .inside ∨ thread.phase = .written)] using held
  · rw [activity] at active
    cases active

@[simp] theorem conflict_record_false (conflicts : Conflicts) (resource : Resource) :
    conflicts.record resource false = conflicts := by cases resource <;> simp [Conflicts.record]

theorem reference_move {current otherThread : Thread} {resource otherResource : Resource}
    (currentGood : ReferenceThread resource current) (otherGood : ReferenceThread otherResource otherThread)
    (tick : Nat) (cells : Cells) (conflicts : Conflicts) (actor : Actor) (code : Instruction)
    (actual : instruction .reference actor resource current.phase = some code) :
    ReferenceThread resource (move tick current otherThread cells conflicts code).thread ∧
      (move tick current otherThread cells conflicts code).conflicts = conflicts := by
  rcases currentGood with ⟨notEarly, activity, held, noFailure, attempted⟩
  cases phase : current.phase with
  | start =>
    have active : current.active = none := by simpa [phase] using activity
    have holding : current.held = none := by simpa [phase] using held
    simp [instruction, phase] at actual
    subst code
    by_cases busy : otherThread.held = some (requiredLock resource)
    · simp [move, Id.run, active, holding, busy, ReferenceThread, phase, noFailure]
    · have separate : otherThread.active ≠ some resource :=
        fun overlap => busy (reference_active_held otherGood overlap)
      simp [move, Id.run, active, holding, busy, separate, ReferenceThread, noFailure]
  | inside =>
    have active : current.active = some resource := by simpa [phase] using activity
    have holding : current.held = some (requiredLock resource) := by simpa [phase] using held
    simp [instruction, phase] at actual
    subst code
    simpa [move, Id.run, active, ReferenceThread, holding, noFailure] using attempted
  | written =>
    have active : current.active = some resource := by simpa [phase] using activity
    have holding : current.held = some (requiredLock resource) := by simpa [phase] using held
    simp [instruction, phase] at actual
    subst code
    simpa [move, Id.run, active, holding, ReferenceThread, noFailure] using attempted
  | releasedEarly => exact False.elim (notEarly phase)
  | ended => simp [instruction, phase] at actual

def ReferenceInvariant (task : Task) (state : Machine) : Prop :=
  ReferenceThread task.firstResource state.first ∧ ReferenceThread task.secondResource state.second ∧
    state.conflicts.primary = false ∧ state.conflicts.secondary = false

theorem reference_initial (task cells) : ReferenceInvariant task (initial cells) :=
  ⟨reference_fresh _, reference_fresh _, rfl, rfl⟩

theorem reference_step (task actor state) (good : ReferenceInvariant task state) :
    ReferenceInvariant task (step .reference task actor state).2 := by
  cases failure : state.failure with
  | some reason => simpa [step, failure] using good
  | none =>
    simp only [step, failure]
    rcases good with ⟨firstGood, secondGood, primary, secondary⟩
    cases actor with
    | first =>
      by_cases enabled : task.firstEnabled = false
      · simpa [activeStep, Machine.thread, Machine.setThread, Task.enabled, enabled, ReferenceInvariant] using
          (show ReferenceInvariant task state from ⟨firstGood, secondGood, primary, secondary⟩)
      · cases code : instruction .reference .first task.firstResource state.first.phase with
        | none =>
          simpa [activeStep, Machine.thread, Machine.setThread, Task.enabled, Task.target, enabled, code, ReferenceInvariant] using
            (show ReferenceInvariant task state from ⟨firstGood, secondGood, primary, secondary⟩)
        | some actual =>
          have moved := reference_move firstGood secondGood state.clock state.cells state.conflicts .first actual code
          simpa [activeStep, Machine.thread, Machine.setThread, Task.enabled, Task.target, other, enabled, code,
            ReferenceInvariant, moved.2] using ⟨moved.1, secondGood, primary, secondary⟩
    | second =>
      by_cases enabled : task.secondEnabled = false
      · simpa [activeStep, Machine.thread, Machine.setThread, Task.enabled, enabled, ReferenceInvariant] using
          (show ReferenceInvariant task state from ⟨firstGood, secondGood, primary, secondary⟩)
      · cases code : instruction .reference .second task.secondResource state.second.phase with
        | none =>
          simpa [activeStep, Machine.thread, Machine.setThread, Task.enabled, Task.target, enabled, code, ReferenceInvariant] using
            (show ReferenceInvariant task state from ⟨firstGood, secondGood, primary, secondary⟩)
        | some actual =>
          have moved := reference_move secondGood firstGood state.clock state.cells state.conflicts .second actual code
          simpa [activeStep, Machine.thread, Machine.setThread, Task.enabled, Task.target, other, enabled, code,
            ReferenceInvariant, moved.2] using ⟨firstGood, moved.1, primary, secondary⟩

theorem reference_all_runs {task cells schedule final}
    (run : TransitionSystem.Runs (Step .reference task) (initial cells) schedule final) :
    ReferenceInvariant task final :=
  TransitionSystem.invariant (by rintro state actor next rfl good; exact reference_step task actor state good)
    (reference_initial task cells) run

def Runnable (task : Task) (actor : Actor) (state : Machine) : Prop :=
  state.failure = none ∧ task.enabled actor = true ∧
    (((state.thread actor).phase = .start ∧
      (state.thread (other actor)).held ≠ some (requiredLock (task.target actor))) ∨
      (state.thread actor).phase = .inside ∨ (state.thread actor).phase = .written)

theorem reference_available (task actor state) (good : ReferenceInvariant task state)
    (runnable : Runnable task actor state) : (step .reference task actor state).1 = .advanced := by
  rcases good with ⟨firstGood, secondGood, _, _⟩
  have currentGood : ReferenceThread (task.target actor) (state.thread actor) := by
    cases actor with
    | first => exact firstGood
    | second => exact secondGood
  have activity := currentGood.2.1
  have holding := currentGood.2.2.1
  rcases runnable with ⟨running, enabled, ⟨phase, free⟩ | phase | phase⟩
  all_goals cases actor
  all_goals simp_all [step, activeStep, instruction, move, Id.run, Machine.thread,
    Machine.setThread, Task.enabled, Task.target, other]

def AtomicThread (thread : Thread) : Prop :=
  (thread.phase = .start ∨ thread.phase = .ended) ∧ thread.active = none ∧ thread.held = none ∧
    thread.lockFailure = false ∧ (thread.used = true → thread.attempted = true)

def AtomicInvariant (state : Machine) : Prop :=
  AtomicThread state.first ∧ AtomicThread state.second ∧
    state.conflicts.primary = false ∧ state.conflicts.secondary = false

theorem atomic_reference_shape {thread} (good : AtomicThread thread) (resource) : ReferenceThread resource thread := by
  rcases good with ⟨phase | phase, active, held, noFailure, attempted⟩
  all_goals simpa [ReferenceThread, phase, active, held, noFailure] using attempted

theorem atomic_move {current otherThread : Thread}
    (good : AtomicThread current) (otherGood : AtomicThread otherThread)
    (tick cells conflicts actor resource code)
    (actual : instruction .atomic actor resource current.phase = some code) :
    AtomicThread (move tick current otherThread cells conflicts code).thread ∧
      (move tick current otherThread cells conflicts code).conflicts = conflicts := by
  rcases good with ⟨phase | phase, active, held, noFailure, attempted⟩
  · simp [instruction, phase] at actual
    subst code
    have separate : otherThread.active ≠ some resource := by rw [otherGood.2.1]; simp
    simp [move, Id.run, active, held, separate, AtomicThread, noFailure]
  · simp [instruction, phase] at actual

theorem atomic_step (task actor state) (good : AtomicInvariant state) :
    AtomicInvariant (step .atomic task actor state).2 := by
  cases failure : state.failure with
  | some reason => simpa [step, failure] using good
  | none =>
    simp only [step, failure]
    rcases good with ⟨firstGood, secondGood, primary, secondary⟩
    cases actor with
    | first =>
      by_cases enabled : task.firstEnabled = false
      · simpa [activeStep, Machine.thread, Machine.setThread, Task.enabled, enabled, AtomicInvariant] using
          (show AtomicInvariant state from ⟨firstGood, secondGood, primary, secondary⟩)
      · cases code : instruction .atomic .first task.firstResource state.first.phase with
        | none =>
          simpa [activeStep, Machine.thread, Machine.setThread, Task.enabled, Task.target, enabled, code, AtomicInvariant] using
            (show AtomicInvariant state from ⟨firstGood, secondGood, primary, secondary⟩)
        | some actual =>
          have moved := atomic_move firstGood secondGood state.clock state.cells state.conflicts .first task.firstResource actual code
          simpa [activeStep, Machine.thread, Machine.setThread, Task.enabled, Task.target, other, enabled, code,
            AtomicInvariant, moved.2] using ⟨moved.1, secondGood, primary, secondary⟩
    | second =>
      by_cases enabled : task.secondEnabled = false
      · simpa [activeStep, Machine.thread, Machine.setThread, Task.enabled, enabled, AtomicInvariant] using
          (show AtomicInvariant state from ⟨firstGood, secondGood, primary, secondary⟩)
      · cases code : instruction .atomic .second task.secondResource state.second.phase with
        | none =>
          simpa [activeStep, Machine.thread, Machine.setThread, Task.enabled, Task.target, enabled, code, AtomicInvariant] using
            (show AtomicInvariant state from ⟨firstGood, secondGood, primary, secondary⟩)
        | some actual =>
          have moved := atomic_move secondGood firstGood state.clock state.cells state.conflicts .second task.secondResource actual code
          simpa [activeStep, Machine.thread, Machine.setThread, Task.enabled, Task.target, other, enabled, code,
            AtomicInvariant, moved.2] using ⟨firstGood, moved.1, primary, secondary⟩

theorem atomic_all_runs {task cells schedule final}
    (run : TransitionSystem.Runs (Step .atomic task) (initial cells) schedule final) : AtomicInvariant final :=
  TransitionSystem.invariant (by rintro state actor next rfl good; exact atomic_step task actor state good)
    (by simp [AtomicInvariant, AtomicThread, initial]) run

end CWE.SynchronizationRuntime
