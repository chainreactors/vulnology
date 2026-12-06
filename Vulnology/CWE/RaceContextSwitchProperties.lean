import Vulnology.CWE.RaceCWE368
import Vulnology.CWE.RaceExecution
import Vulnology.CWE.RaceContextSwitchRuntime

namespace CWE.ContextSwitchRuntime

theorem atomic_has_no_pending_begin {before event after occurrence source target}
    (move : Step .atomic before event after) :
    ¬ (interpretation .atomic).beginSwitch before event after occurrence source target := by
  rintro ⟨running, idle, unused, _, _, beginEvent, _, pending⟩
  subst event
  change after = step .atomic before _ at move
  rw [move] at pending
  simp [step, running, activeStep, idle, unused, record] at pending

theorem atomic_all_schedules_safe (state : Machine) :
    ¬ ContextSwitchRace (interpretation .atomic) state := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, move, _, _, began, _⟩
  exact atomic_has_no_pending_begin move began

theorem bound_requests_cannot_misattribute {before event after occurrence source target}
    (pending : (interpretation .bound).pending before occurrence source target)
    (boundary : securityClass source ≠ securityClass target)
    (move : Step .bound before event after) :
    ¬ (interpretation .bound).attackerEffect before event after occurrence source target := by
  rintro ⟨requestEvent, running, _, sameSwitch, proposed, _⟩
  subst event
  change after = step .bound before _ at move
  have targetShown := pending.2.1
  have exactProposals : after.proposals = before.proposals ++ [⟨occurrence, target, target⟩] := by
    rw [move]
    simp [step, running, activeStep, sameSwitch, targetShown, record]
  have sameProposals : ([⟨occurrence, target, target⟩] : List Proposal) = [⟨occurrence, target, source⟩] :=
    List.append_cancel_left (exactProposals.symm.trans proposed)
  have sameAuthority := congrArg Proposal.authority (List.cons.inj sameProposals).1
  exact boundary (congrArg securityClass sameAuthority.symm)

theorem bound_all_schedules_safe (state : Machine) :
    ¬ ContextSwitchRace (interpretation .bound) state := by
  apply no_attacker_effect_excludes_contextSwitchRace
  intro before event after occurrence source target pending boundary move
  exact bound_requests_cannot_misattribute pending boundary move

theorem inaccessible_requests_cannot_stage {before event after occurrence source target}
    (pending : (interpretation .inaccessible).pending before occurrence source target)
    (move : Step .inaccessible before event after) :
    ¬ (interpretation .inaccessible).attackerEffect before event after occurrence source target := by
  rintro ⟨requestEvent, running, succeeded, sameSwitch, _, _⟩
  subst event
  change after = step .inaccessible before _ at move
  rw [move] at succeeded
  have targetShown := pending.2.1
  simp [step, running, activeStep, sameSwitch, targetShown, record] at succeeded

theorem inaccessible_all_schedules_safe (state : Machine) :
    ¬ ContextSwitchRace (interpretation .inaccessible) state := by
  apply no_attacker_effect_excludes_contextSwitchRace
  intro before event after occurrence source target pending _ move
  exact inaccessible_requests_cannot_stage pending move

end CWE.ContextSwitchRuntime
