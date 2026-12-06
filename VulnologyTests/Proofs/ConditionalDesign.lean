import Vulnology.CWE.ConditionalDesign

namespace VulnologyTests.Proofs.ConditionalDesign

theorem case_511_design : (
open CWE CWE.ConditionalDesign in ∀ {C Q O : Type} {m : Review C Q O} {c}, LogicOrTimeBomb m c ↔ m.embedded c ∧ ∃ q kind op scope, m.condition c q kind ∧ m.legitimate op scope ∧ m.disruptivePlan c q op ∧ m.designedToDisrupt c q op
) :=
Iff.rfl

theorem case_511_complete_public_paths : (
open CWE CWE.ConditionalDesign in ∀ {C Q O : Type} {m : Review C Q O} {c}, (∀ q op, ¬ m.disruptivePlan c q op) → ¬ LogicOrTimeBomb m c
) :=
CWE.ConditionalDesign.all_paths_public

theorem case_511_absent_intent : (
open CWE CWE.ConditionalDesign in ∀ {C Q O : Type} {m : Review C Q O} {c}, (∀ q op, ¬ m.designedToDisrupt c q op) → ¬ LogicOrTimeBomb m c
) :=
CWE.ConditionalDesign.no_disruptive_intent

theorem case_511_no_condition : (
open CWE CWE.ConditionalDesign in ∀ {C Q O : Type} {m : Review C Q O} {c}, (∀ q k, ¬ m.condition c q k) → ¬ LogicOrTimeBomb m c
) :=
CWE.ConditionalDesign.no_condition

theorem case_511_independent_reports : (
open CWE CWE.ConditionalDesign in ∀ {C Q O : Type} (m : Review C Q O) (c : C) (events : C → O → Prop) (hidden : C → Prop), LogicOrTimeBomb {m with observedDisruption := events, concealed := hidden} c ↔ LogicOrTimeBomb m c
) :=
CWE.ConditionalDesign.independent_of_incidents

theorem case_511_pure_return : (
open CWE CWE.ConditionalDesign in ∀ {V : Type} {actual approved : V}, actual = approved → ∀ intent appearance hidden : Prop, ¬ LogicOrTimeBomb (pureResult actual approved intent appearance hidden) ()
) :=
CWE.ConditionalDesign.exact_public_result

theorem case_511_logic_only : (
open CWE CWE.ConditionalDesign in ∀ intent appearance hidden : Prop, (publicResult .logical intent appearance hidden).condition () () .logical ∧ ¬ LogicOrTimeBomb (publicResult .logical intent appearance hidden) ()
) :=
CWE.ConditionalDesign.public_conditional .logical

theorem case_511_time_only : (
open CWE CWE.ConditionalDesign in ∀ intent appearance hidden : Prop, (publicResult .elapsedTime intent appearance hidden).condition () () .elapsedTime ∧ ¬ LogicOrTimeBomb (publicResult .elapsedTime intent appearance hidden) ()
) :=
CWE.ConditionalDesign.public_conditional .elapsedTime

theorem case_511_suspicion_only : (
open CWE CWE.ConditionalDesign in ∀ {C Q O : Type} {m : Review C Q O} {c}, EmbeddedMaliciousCode m.toCodeReview c → (∀ q op, ¬ m.disruptivePlan c q op) → EmbeddedMaliciousCode m.toCodeReview c ∧ ¬ LogicOrTimeBomb m c
) :=
CWE.ConditionalDesign.suspicion_without_plan

theorem case_511_to_506 : (
open CWE CWE.ConditionalDesign in ∀ {C Q O : Type} {m : Review C Q O} {c}, LogicOrTimeBomb m c → m.appearsMalicious c → EmbeddedMaliciousCode m.toCodeReview c
) :=
CWE.ConditionalDesign.conditional_to_506

theorem case_511_without_506 : (
open CWE CWE.ConditionalDesign in ∀ {C Q O : Type} {m : Review C Q O} {c}, LogicOrTimeBomb m c → ¬ m.appearsMalicious c → LogicOrTimeBomb m c ∧ ¬ EmbeddedMaliciousCode m.toCodeReview c
) :=
CWE.ConditionalDesign.conditional_without_506

end VulnologyTests.Proofs.ConditionalDesign
