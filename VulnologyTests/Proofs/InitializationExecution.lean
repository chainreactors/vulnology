import Vulnology.CWE.InitializationExecution

namespace VulnologyTests.Proofs.InitializationExecution

theorem case_1419_to_665_postcondition_at_the_completed_attempt : (
open CWE CWE.InitializationProtocol in ∀ {program environment} (context : AttemptContext program environment) attempt,
  context.post.model.due context.target context.post.state.current → IncorrectResourceInitialization context.model attempt →
    ImproperInitialization context.post.model context.target context.post.state.current
) :=
by
  intro program environment context attempt due
  rintro ⟨violation, target, moment, scope, _, sameTarget, sameMoment⟩
  subst target
  subst moment
  exact ⟨scope, due, rfl, violation.2⟩

end VulnologyTests.Proofs.InitializationExecution
