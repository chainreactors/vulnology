import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.AssertionExecution

namespace CWE

variable {Context Input State Event Site : Type}

/-- CWE-617's explicit alternatives are application exit, or other behavior
more severe than necessary. Acceptability cannot waive an assertion-caused
application exit. The assertion failure and consequence share the same step. -/
def ReachableAssertion (m : AssertionExecution Context Input State Event Site) (context : Context) : Prop :=
  m.inScope context ∧ ∃ input events before event after site,
    m.attackerCanSupply context input ∧
    TransitionSystem.Runs (m.step context input) (m.initial context input) events before ∧
    m.step context input before event after ∧
    m.assertionFailed context input before event after site ∧
    (m.applicationExit before after ∨ m.moreSevereThanNecessary context input site before after)

theorem noAttackerInput_excludes_reachableAssertion
    {m : AssertionExecution Context Input State Event Site} {context : Context}
    (absent : ∀ input, ¬ m.attackerCanSupply context input) : ¬ ReachableAssertion m context := by
  rintro ⟨_, input, _, _, _, _, _, attack, _⟩
  exact absent input attack

theorem noReachableAssertionFailure_excludes_617
    {m : AssertionExecution Context Input State Event Site} {context : Context}
    (absent : ∀ input events before event after site,
      m.attackerCanSupply context input →
      TransitionSystem.Runs (m.step context input) (m.initial context input) events before →
      m.step context input before event after → ¬ m.assertionFailed context input before event after site) :
    ¬ ReachableAssertion m context := by
  rintro ⟨_, input, events, before, event, after, site, attack, reached, step, failed, _⟩
  exact absent input events before event after site attack reached step failed

end CWE
