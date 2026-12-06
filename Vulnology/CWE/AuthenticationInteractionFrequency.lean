import Vulnology.CWE.AuthenticationAttemptModel
import Vulnology.CWE.CWE799InteractionFrequency

namespace CWE

/-- The restriction key may identify a shared account or network. Transfer
requires independent attribution of the selected failures to this actor on
the same history, and a sufficiently strict approved interaction budget. -/
theorem failedAttempts_imply_interactionFrequency [DecidableEq Key]
    {m : AuthenticationAttemptRestriction Key} {w : AuthenticationAttemptWindow Key}
    {f : InteractionFrequency A C (AuthenticationAttemptEvent Key)} {a c limit}
    (possible : f.feasible a c) (sameHistory : f.events c = m.events)
    (attributed : ∀ e ∈ m.events, w.Contains e → f.counts a c e = true)
    (applies : f.maximum a c = some limit) (budget : limit ≤ w.budget)
    (violation : ImproperAuthenticationAttemptRestriction m w) :
    ImproperControlOfInteractionFrequency f a c := by
  refine ⟨possible, limit, applies, ?_⟩
  unfold InteractionFrequency.count
  rw [sameHistory]
  apply Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt budget violation.2.2.2.2.2)
  exact List.countP_mono_left (fun e mem h => attributed e mem (of_decide_eq_true h))

/-- Two actors can contribute one failed request each to the same account key.
The account's attempt limit and the first actor's interaction limit then differ. -/
theorem shared_key_does_not_establish_actor_frequency :
    let events : List (AuthenticationAttemptEvent Unit) := [⟨(), 0, .failed⟩, ⟨(), 1, .failed⟩]
    let m : AuthenticationAttemptRestriction Unit :=
      ⟨events, fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩
    let f : InteractionFrequency Bool Unit (AuthenticationAttemptEvent Unit) :=
      ⟨fun _ _ => True, fun _ _ => some 1, fun _ => events,
       fun actor _ event => actor == (event.moment == 1)⟩
    ImproperAuthenticationAttemptRestriction m ⟨(), 1, 2, 1⟩ ∧
      ¬ ImproperControlOfInteractionFrequency f false () := by
  dsimp only
  refine ⟨⟨trivial, trivial, trivial, trivial, by decide, by decide⟩, ?_⟩
  apply bounded_interactions_exclude_frequency_error
  intro n eq
  have : 1 = n := Option.some.inj eq
  subst n
  decide

end CWE
