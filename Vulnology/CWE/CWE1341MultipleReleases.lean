import Vulnology.Theories.EventOrder

namespace CWE

/-- The subject identifies a resource or handle independently of its variable name.
Opened records a successful open. Attempted records the call, including an unsuccessful close. -/
structure ReleaseCalls (Resource Moment : Type) extends EventOrder.Strict Moment where
  opened : Resource → Moment → Prop
  attempted : Resource → Moment → Prop

abbrev ReleaseCalls.SinceOpen (c : ReleaseCalls R T) (r : R) (first last : T) :=
  c.before first last ∧ ¬ ∃ mid, c.before first mid ∧ c.before mid last ∧ c.opened r mid

abbrev MultipleReleasesOfSameResourceOrHandle (c : ReleaseCalls R T) (r : R) (last : T) :=
  c.attempted r last ∧ ∃ first, c.attempted r first ∧ c.SinceOpen r first last

theorem interveningOpen_excludes_repeatedRelease {c : ReleaseCalls R T} {r : R} {last : T}
    (reopened : ∀ first, c.attempted r first → c.before first last →
      ∃ mid, c.before first mid ∧ c.before mid last ∧ c.opened r mid) :
    ¬ MultipleReleasesOfSameResourceOrHandle c r last := by
  rintro ⟨_, first, attempt, prior, noOpen⟩
  exact noOpen (reopened first attempt prior)

end CWE
