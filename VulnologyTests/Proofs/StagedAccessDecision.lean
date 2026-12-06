import Vulnology.CWE.StagedAccessDecision

namespace VulnologyTests.Proofs.StagedAccessDecision

theorem case_654_primary_only : (
open CWE CWE.AuthenticationMethodUse CWE.StagedAccessDecision in
∀ w, RelianceOnSingleFactorInSecurityDecision (review primaryOnly w) () ()
) :=
CWE.StagedAccessDecision.primary_exclusive

theorem case_654_required_pair : (
open CWE CWE.AuthenticationMethodUse CWE.StagedAccessDecision in
∀ w, ¬ RelianceOnSingleFactorInSecurityDecision (review both w) () ()
) :=
CWE.StagedAccessDecision.both_required

theorem case_654_step_up_not_exclusive : (
open CWE CWE.AuthenticationMethodUse CWE.StagedAccessDecision in
∀ w f, ¬ (review stepUp w).decidesOn () f (fun _ => True)
) :=
CWE.StagedAccessDecision.step_up_not_exclusive

theorem case_654_step_up_predominance : (
open CWE CWE.AuthenticationMethodUse CWE.StagedAccessDecision in
∀ w, RelianceOnSingleFactorInSecurityDecision (review stepUp w) () () ↔ w.weight true < w.weight false
) :=
CWE.StagedAccessDecision.predominant_iff

theorem case_309_to_654_password_callback_determines_the_restricted_decision : (
open CWE CWE.StagedAccessDecision in ∀ {S M : Type} (methods : AuthenticationMethodUse S M) site (run : Gate) (w : Workload),
  (∀ method, methods.primaryUsed site method → methods.passwordSystem method →
    ∃ cases : Bool → Prop, (∃ c, cases c) ∧ ((∀ c, cases c) ∨ majority w cases) ∧
      ∀ c, cases c → ∀ v, run c v = v .primary) →
  PasswordPrimaryAuthentication methods site → RelianceOnSingleFactorInSecurityDecision (review run w) () ()
) :=
by
  intro S M methods site run w binds
  rintro ⟨_, method, active, password⟩
  obtain ⟨cases, inhabited, covered, determines⟩ := binds method active password
  exact CWE.StagedAccessDecision.primary_on_reviewed_cases w cases inhabited covered determines

theorem case_309_password_primary_with_a_required_independent_verifier : (
open CWE CWE.AuthenticationMethodUse CWE.StagedAccessDecision in ∀ w : Workload,
  let methods := ofCalls (fun method : Bool => method = true) (fun _ : Unit => True)
    (fun _ => [(.primary, true), (.additional, false)])
  PasswordPrimaryAuthentication methods () ∧ ¬ RelianceOnSingleFactorInSecurityDecision (review both w) () ()
) :=
open CWE CWE.StagedAccessDecision in fun w => ⟨⟨trivial, true, List.Mem.head _, rfl⟩, both_required w⟩

end VulnologyTests.Proofs.StagedAccessDecision
