import Vulnology.Theories.Material
import Vulnology.CWE.AuthorizationObservation

namespace CWE.Authorization

inductive Rule where
  | missing | incorrect | improper
  deriving DecidableEq

abbrev Rule.holds (q : Rule) (a : Authorization Unit) : Prop :=
  match q with
  | .missing => MissingAuthorization a ()
  | .incorrect => IncorrectAuthorization a ()
  | .improper => ImproperAuthorization a ()

structure Criteria where
  required : Option Bool
  entitled : Option Bool
  deriving Lean.FromJson

inductive Unknown where
  | requirement | entitlement
  deriving DecidableEq

variable {Context : Type u} {ctx : Context}

/-- The callback and its configuration are observable independently of any
subsequent access to the protected resource. -/
structure CheckRecord {Context : Type u} (ctx : Context) where
  configured : Bool
  decision : Option Bool

def CheckRecord.forDecision (o : CheckRecord ctx) (required entitled delivered : Bool) : Authorization Unit :=
  let complete : Observation ctx := ⟨o.configured, o.decision, delivered⟩
  complete.model ⟨fun _ => required = true, fun _ => entitled = true⟩

private instance (q : Rule) (o : CheckRecord ctx) (required entitled delivered : Bool) :
    Decidable (q.holds (o.forDecision required entitled delivered)) := by
  cases q <;> dsimp [Rule.holds, CheckRecord.forDecision, Observation.model, MissingAuthorization,
    IncorrectAuthorization, ImproperAuthorization, Applies, CheckCorrect, DecisionCorrect, Decision.Correct,
    Decision.Agrees] <;> infer_instance

private theorem every_delivery_iff (q : Rule) (o : CheckRecord ctx) (r i d : Bool) :
    (∀ delivered : Bool, q.holds (o.forDecision r i delivered)) ↔ q.holds (o.forDecision r i d) := by
  constructor
  · exact fun all => all d
  · intro h delivered
    cases q <;> exact h

/-- Return a verdict for a missing input only when both possible values give it. -/
private def consensus (reason : Unknown) (input : Option Bool) (run : Bool → Except Unknown Bool) :
    Except Unknown Bool := do
  match input with
  | some value => run value
  | none =>
    let no ← run false
    let yes ← run true
    if no = yes then return no else .error reason

abbrev Compatible (input : Option Bool) (value : Bool) := input = none ∨ input = some value

private theorem consensus_agrees {reason input run answer value}
    (ok : consensus reason input run = .ok answer) (compatible : Compatible input value) :
    run value = .ok answer := by
  cases input with
  | some b =>
    obtain rfl : b = value := by simpa [Compatible] using compatible
    exact ok
  | none =>
    cases no : run false <;> cases yes : run true <;> cases value <;>
      simp_all [consensus, bind, Except.bind, pure, Except.pure] <;> split at ok <;> simp_all

def CheckRecord.evaluate (o : CheckRecord ctx) (q : Rule) (c : Criteria) : Except Unknown Bool :=
  consensus .requirement c.required fun r => consensus .entitlement c.entitled fun i =>
    .ok (decide (∀ d : Bool, q.holds (o.forDecision r i d)))

theorem CheckRecord.evaluated_iff (o : CheckRecord ctx) (q : Rule) (c : Criteria) (answer r i delivered : Bool)
    (evaluated : o.evaluate q c = .ok answer) (required : Compatible c.required r)
    (entitled : Compatible c.entitled i) : answer = true ↔ q.holds (o.forDecision r i delivered) := by
  have selected := consensus_agrees evaluated required
  have observed : (Except.ok (decide (∀ d : Bool, q.holds (o.forDecision r i d))) : Except Unknown Bool) = .ok answer :=
    consensus_agrees (run := fun v => .ok (decide (∀ d : Bool, q.holds (o.forDecision r v d)))) selected entitled
  have answerEq := Except.ok.inj observed
  rw [← answerEq]
  exact decide_eq_true_iff.trans (every_delivery_iff q o r i delivered)

/-- Successful evaluation justifies the same verdict for every compatible policy.
A negative witness excludes a violation for every such policy. -/
abbrev CheckRecord.possibleViolation (o : CheckRecord ctx) (q : Rule) (c : Criteria) :=
  ∃ r i, Compatible c.required r ∧ Compatible c.entitled i ∧ ∀ d : Bool, q.holds (o.forDecision r i d)

private theorem has_completion (input : Option Bool) : ∃ value, Compatible input value := by
  cases input with
  | none => exact ⟨false, Or.inl rfl⟩
  | some value => exact ⟨value, Or.inr rfl⟩

theorem CheckRecord.possible_iff (o : CheckRecord ctx) (q : Rule) (c : Criteria) (answer : Bool)
    (evaluated : o.evaluate q c = .ok answer) : answer = true ↔ o.possibleViolation q c := by
  constructor
  · intro positive
    obtain ⟨r, hr⟩ := has_completion c.required
    obtain ⟨i, hi⟩ := has_completion c.entitled
    exact ⟨r, i, hr, hi, fun d => (o.evaluated_iff _ _ _ _ _ d evaluated hr hi).mp positive⟩
  · rintro ⟨r, i, hr, hi, all⟩
    exact (o.evaluated_iff _ _ _ _ _ true evaluated hr hi).mpr (all true)

end CWE.Authorization
