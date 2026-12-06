import Vulnology.CWE.RaceSynchronizationInterpretation

/-! Source-operation views over the existing 362/366 interpretation. The
approved fixed program's original four source functions must first refine the
same mode. These views neither execute a scheduler nor infer a memory model. -/
namespace CWE.RaceSynchronizationSource

open SynchronizationRuntime

/-- Keep all original resource/window fields; the transition and successful
modification status come from this exact source step operation. -/
def raceWindow (operation : SynchronizationInterpretation.StepOperation) (mode : Mode) (task : Task) :
    RaceWindow Machine Actor Resource Actor :=
  {RaceSynchronization.raceWindow mode task with
    synchronization := SynchronizationInterpretation.protocol operation task
    modifies := fun before actor after resource =>
      (operation task actor before).1 = .advanced ∧ RaceSynchronization.writes mode task before actor resource ∧
      after.cells.read resource ≠ before.cells.read resource}

/-- Snapshot validity, simultaneous threads and the finite instruction grammar
remain original; actual source transitions and use status are bound together. -/
def threadUse (operation : SynchronizationInterpretation.StepOperation) (mode : Mode) (task : Task) :
    ThreadResourceUse Machine Actor Resource Actor :=
  {RaceSynchronization.threadUse mode task with
    step := fun before actor after => after = (operation task actor before).2
    uses := fun before event _ resource actor =>
      event = actor ∧ (before.thread actor).active = some resource ∧
      RaceSynchronization.writes mode task before actor resource ∧ (operation task event before).1 = .advanced}

theorem original_raceWindow (mode : Mode) (task : Task) :
    raceWindow (step mode) mode task = RaceSynchronization.raceWindow mode task := rfl

theorem original_threadUse (mode : Mode) (task : Task) :
    threadUse (step mode) mode task = RaceSynchronization.threadUse mode task := rfl

end CWE.RaceSynchronizationSource
