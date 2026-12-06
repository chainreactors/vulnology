import Vulnology.CWE.RaceCWE367
import Vulnology.CWE.RaceExecution
import Vulnology.CWE.RaceCheckUseRuntime

namespace CWE.CheckUseRuntime

theorem rechecked_use_has_true_conclusion {before event after designation ticket}
    (move : Step .rechecked before event after)
    (relied : (interpretation .rechecked).reliesOn before event after designation ticket) :
    conclusion before designation ticket := by
  rcases relied with ⟨running, stored, same, useEvent, success, _⟩
  refine ⟨same, ?_⟩
  by_cases valid : allowed before designation ticket.policy
  · exact valid
  · rcases useEvent with useEvent | useEvent <;> subst event
    all_goals
      change after = step .rechecked before _ at move
      rw [move] at success
      simp [step, running, activeStep, stored, same, valid, record] at success

theorem rechecked_all_schedules_safe (initial : Machine) :
    ¬ TimeOfCheckUseRace (interpretation .rechecked) initial := by
  apply check_stability_excludes_timeOfCheckUseRace
  intro events before check checked between beforeUse use after designation ticket
    _ _ _ _ _ _ move relied
  exact rechecked_use_has_true_conclusion move relied

theorem atomic_has_no_separate_check {before event after designation ticket}
    (move : Step .atomicOnly before event after) :
    ¬ (interpretation .atomicOnly).checks before event after designation ticket := by
  rintro ⟨running, checkEvent, _, _, _, success⟩
  subst event
  change after = step .atomicOnly before _ at move
  rw [move] at success
  simp [step, running, activeStep, record] at success

theorem atomic_all_schedules_safe (initial : Machine) :
    ¬ TimeOfCheckUseRace (interpretation .atomicOnly) initial := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, move, _, checked, _⟩
  exact atomic_has_no_separate_check move checked

end CWE.CheckUseRuntime
