import Vulnology.CWE.AuthenticationInteractionFrequency

namespace VulnologyTests.Proofs.AuthenticationInteractionFrequency

theorem case_307_actor_counted_failures : (
open CWE in ∀ {Key A C : Type} [DecidableEq Key] {m : AuthenticationAttemptRestriction Key} {w : AuthenticationAttemptWindow Key} {f : InteractionFrequency A C (AuthenticationAttemptEvent Key)} {a c limit}, f.feasible a c → f.events c = m.events → (∀ e ∈ m.events, w.Contains e → f.counts a c e = true) → f.maximum a c = some limit → limit ≤ w.budget → ImproperAuthenticationAttemptRestriction m w → ImproperControlOfInteractionFrequency f a c
) :=
@CWE.failedAttempts_imply_interactionFrequency

theorem case_307_shared_key_two_actors : (
open CWE in let events : List (AuthenticationAttemptEvent Unit) := [⟨(), 0, .failed⟩, ⟨(), 1, .failed⟩]
    let m : AuthenticationAttemptRestriction Unit :=
      ⟨events, fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩
    let f : InteractionFrequency Bool Unit (AuthenticationAttemptEvent Unit) :=
      ⟨fun _ _ => True, fun _ _ => some 1, fun _ => events,
       fun actor _ event => actor == (event.moment == 1)⟩
    ImproperAuthenticationAttemptRestriction m ⟨(), 1, 2, 1⟩ ∧
      ¬ ImproperControlOfInteractionFrequency f false ()
) :=
@CWE.shared_key_does_not_establish_actor_frequency

end VulnologyTests.Proofs.AuthenticationInteractionFrequency
