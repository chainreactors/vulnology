import Vulnology.CWE.AuthorizationRules
import Vulnology.CWE.AuthenticationModel
import Vulnology.CWE.OutputPredictability

/-! A CAPTCHA challenges a non-human actor's ability to produce an answer
accepted by the deployed verifier. A reviewed recognition or guessing result
is scoped to that challenge, actor, input and assessment budget. -/
namespace CWE.HumanChallenge

inductive Method where | guessing | recognition deriving DecidableEq, Repr

structure Use (Site Challenge Actor Reading : Type) where
  applied : Site → Option Challenge
  separatesHuman : Site → Challenge → Prop
  nonHuman : Actor → Prop
  budget : Site → Challenge → Nat
  /-- Measures the capability to supply an accepted answer without human help.
  The review fixes available inputs and specifies the disqualifying threshold. -/
  capability : Site → Challenge → Actor → PredictionLimit (Method × Nat) Reading

variable {Site Challenge Actor Reading Identity Evidence : Type}

abbrev Use.Established (m : Use Site Challenge Actor Reading) (s : Site) (c : Challenge) (a : Actor)
    (method : Method) (cost : Nat) : Prop :=
  m.applied s = some c ∧ m.separatesHuman s c ∧ m.nonHuman a ∧
    cost ≤ m.budget s c ∧ (m.capability s c a).shortfall (method, cost)

abbrev _root_.CWE.GuessableCaptcha (m : Use Site Challenge Actor Reading) (s : Site) : Prop :=
  ∃ c a method cost, m.Established s c a method cost

theorem alternatives (m : Use Site Challenge Actor Reading) (s : Site) : GuessableCaptcha m s ↔
    ∃ c a n, m.Established s c a .guessing n ∨ m.Established s c a .recognition n := by
  constructor
  · rintro ⟨c, a, method, n, h⟩
    cases method with
    | guessing => exact ⟨c, a, n, Or.inl h⟩
    | recognition => exact ⟨c, a, n, Or.inr h⟩
  · rintro ⟨c, a, n, h | h⟩
    · exact ⟨c, a, .guessing, n, h⟩
    · exact ⟨c, a, .recognition, n, h⟩

theorem absent {m : Use Site Challenge Actor Reading} {s : Site} (h : m.applied s = none) :
    ¬ GuessableCaptcha m s := by
  rintro ⟨_, _, _, _, used, _⟩
  rw [h] at used
  cases used

theorem within_limit {m : Use Site Challenge Actor Reading} {s : Site}
    (bounded : ∀ c a method n, m.applied s = some c → m.nonHuman a → n ≤ m.budget s c →
      ¬ (m.capability s c a).shortfall (method,n)) : ¬ GuessableCaptcha m s := by
  rintro ⟨c,a,method,n,used,_,machine,budget,enough⟩
  exact bounded c a method n used machine budget enough

/-- A feasible challenge response and actual authorization of an operation are
different facts. This bridge needs an accepted, prohibited operation by the
same non-human actor at the reviewed site. -/
theorem to_863 {m : Use Site Challenge Actor Reading} {s c a method n} (h : m.Established s c a method n)
    (z : Authorization (Site × Actor)) (required : z.Applies (s,a))
    (mustBeHuman : m.nonHuman a → ¬ z.access.intended (s,a)) (granted : z.check (s,a) = some true) :
    IncorrectAuthorization z (s,a) :=
  ⟨required, true, granted, fun agrees => mustBeHuman h.2.2.1 (agrees.mp rfl)⟩

theorem without_863 {m : Use Site Challenge Actor Reading} {s : Site} (h : GuessableCaptcha m s)
    (z : Authorization (Site × Actor)) (a : Actor) (checked : z.CheckCorrect (s,a)) :
    GuessableCaptcha m s ∧ ¬ IncorrectAuthorization z (s,a) := by
  refine ⟨h, ?_⟩
  rintro ⟨_, decision, actual, wrong⟩
  obtain ⟨d, recorded, agrees⟩ := checked
  exact wrong (Option.some.inj (recorded.symm.trans actual) ▸ agrees)

/-- A challenge that separates people from machines is not by itself proof of
a claimed identity. The identity bridge requires a real, unsupported acceptance. -/
theorem to_1390 {m : Use Site Challenge Actor Reading} {s c a method n} (h : m.Established s c a method n)
    (auth : Authentication (Site × Actor) Identity Evidence) (applies : auth.Applies (s,a))
    (accepted : auth.check (s,a) = some true)
    (challengeAlone : m.nonHuman a → ¬ auth.Proven (s,a)) : WeakAuthentication auth (s,a) :=
  weakAuthentication_iff_unsupported_acceptance.mpr ⟨applies, accepted, challengeAlone h.2.2.1⟩

theorem without_1390 {m : Use Site Challenge Actor Reading} {s : Site} (h : GuessableCaptcha m s)
    (auth : Authentication (Site × Actor) Identity Evidence) (a : Actor) (verified : auth.CheckSufficient (s,a)) :
    GuessableCaptcha m s ∧ ¬ WeakAuthentication auth (s,a) :=
  ⟨h, fun weak => weak.2.2 verified⟩

end CWE.HumanChallenge
