import Vulnology.CWE.RaceSynchronizationInterpretation

namespace CWE.RaceSynchronization

open SynchronizationRuntime

theorem invalidThreadWrite_with_exclusive_modification
    {mode : Mode} {task : Task} {initialState : Machine}
    (weakness : ThreadExecutionRace (threadUse mode task) initialState)
    (required : ∀ resource, task.shared resource → task.required resource = true)
    (changed : ∀ before event after resource actor,
      (threadUse mode task).uses before event after resource actor →
      ¬ (threadUse mode task).validUse before event resource actor →
      Step mode task before event after → after.cells.read resource ≠ before.cells.read resource) :
    ConcurrentExecutionRace (raceWindow mode task) initialState := by
  rcases weakness with ⟨events, before, event, after, resource, modifier, owner,
    run, step, _, _, _, different, together, use, invalid⟩
  obtain ⟨modifierEnabled, ownerEnabled, modifierTarget, ownerTarget, modifierActive,
    ownerActive, conflict⟩ := together
  have shared : task.shared resource := by
    cases modifier <;> cases owner <;> simp_all [Task.shared, Task.enabled, Task.target]
  have modification := changed before event after resource modifier use invalid step
  obtain ⟨actor, _, write, advanced⟩ := use
  subst event
  exact ⟨events, before, modifier, after, resource, owner, modifier, run, step, trivial,
    shared, required resource shared, ownerActive, ⟨⟨Ne.symm different, conflict⟩, ownerActive,
    modifierActive⟩, Ne.symm different, rfl, advanced, write, modification⟩

end CWE.RaceSynchronization
