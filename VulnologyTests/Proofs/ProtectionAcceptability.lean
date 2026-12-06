import Vulnology.CWE.ProtectionAcceptability

namespace VulnologyTests.Proofs.ProtectionAcceptability

theorem case_655_burden_and_response : (
open CWE CWE.SecurityUsability in ∀ {S U : Type} {protects : S → Prop} {s : S}, protects s → ∀ (h : HumanFactors S U) (u : U), InsufficientPsychologicalAcceptability protects h s u ↔ h.response s u
) :=
CWE.SecurityUsability.causal_condition

theorem case_655_no_causal_encouragement : (
open CWE CWE.SecurityUsability in ∀ {S U : Type} {protects : S → Prop} {h : HumanFactors S U} {s u}, (∀ b a i, h.excessive s u b → ¬ h.encourages s u b a i) → ¬ InsufficientPsychologicalAcceptability protects h s u
) :=
CWE.SecurityUsability.no_encouragement

theorem case_655_population_and_intent : (
open CWE CWE.SecurityUsability in ∀ mode : Intent, InsufficientPsychologicalAcceptability (fun _ => True) (inconvenience mode) () false ∧ ¬ InsufficientPsychologicalAcceptability (fun _ => True) (inconvenience mode) () true
) :=
CWE.SecurityUsability.benign_response

end VulnologyTests.Proofs.ProtectionAcceptability
