import Vulnology.CWE.BehavioralChangeSource
import Vulnology.CWE.BehavioralChangeRelations

namespace CWE.BehavioralChangeExamples

open BehavioralChange.Source

set_option maxRecDepth 4096

abbrev snapshot (value revision version environment : String) : Snapshot :=
  let source := "function label(): string { return \"" ++ value ++ "\"; }"
  ⟨⟨⟨"typescript", revision, "label"⟩, version, environment⟩, source,
    ⟨"witness-constant-return-source/1", "typescript", revision, "label", ⟨0, source.utf8ByteSize⟩⟩⟩

abbrev input : Input :=
  ⟨"service", "client", snapshot "green" "before" "v1" "linux", snapshot "blue" "after" "v2" "linux"⟩

abbrev receiptFor (input : Input) : Receipt :=
  ⟨"witness-behavioral-change/1", input.component, input.partner, input.before.deployment,
    input.after.deployment, some true, some true, some false, some true⟩

abbrev receipt := receiptFor input
abbrev history : List (AuditedEvaluation.Audit (Except Failure Bool)) := [⟨3, .error .unknownReceipt⟩]
abbrev evidence : Evidence :=
  ⟨⟨"service", "client", input.before.deployment, input.after.deployment, true, true, false, true⟩,
    "green", "blue"⟩

theorem an_unknown_but_manageable_version_change_is_439 :
    BehavioralChangeInNewVersionOrEnvironment evidence.model () := by
  rw [evidence_violation_iff]
  decide

theorem a_known_but_unmanageable_change_is_439 :
    BehavioralChangeInNewVersionOrEnvironment
      { evidence with approval := { evidence.approval with known := true, manageable := false } }.model () := by
  rw [evidence_violation_iff]
  decide

theorem known_and_manageable_is_not_439 :
    ¬ BehavioralChangeInNewVersionOrEnvironment
      { evidence with approval := { evidence.approval with known := true } }.model () := by
  rw [evidence_violation_iff]
  decide

theorem environment_change_does_not_require_a_new_version :
    BehavioralChangeInNewVersionOrEnvironment
      { evidence with approval := { evidence.approval with
        after := { evidence.approval.before with environment := "windows" } } }.model () := by
  rw [evidence_violation_iff]
  decide

theorem version_labels_without_a_transition_do_not_establish_439 :
    ¬ BehavioralChangeInNewVersionOrEnvironment
      { evidence with approval := { evidence.approval with transitioned := false } }.model () := by
  rw [evidence_violation_iff]
  decide

theorem a_changed_result_without_version_or_environment_change_is_not_439 :
    ¬ BehavioralChangeInNewVersionOrEnvironment
      { evidence with approval := { evidence.approval with after := evidence.approval.before } }.model () := by
  rw [evidence_violation_iff]
  decide

theorem changed_versions_with_the_same_behavior_do_not_establish_439 :
    ¬ BehavioralChangeInNewVersionOrEnvironment { evidence with final := evidence.initial }.model () := by
  rw [evidence_violation_iff]
  decide

theorem a_noninteracting_partner_does_not_supply_a_witness :
    ¬ BehavioralChangeInNewVersionOrEnvironment
      { evidence with approval := { evidence.approval with interacting := false } }.model () := by
  rw [evidence_violation_iff]
  decide

theorem the_same_entity_cannot_supply_both_roles :
    ¬ BehavioralChangeInNewVersionOrEnvironment
      { evidence with approval := { evidence.approval with partner := "service" } }.model () := by
  rw [evidence_violation_iff]
  decide

def alternatives : BehavioralEvolution.Model Unit Nat Bool Unit Nat Bool Unit where
  inScope _ := True
  interacts _ entity partner _ := entity = 0 ∧ partner = 1
  transitions _ _ before after := before = false ∧ after = true
  version _ snapshot := snapshot
  environment _ := ()
  behavior _ _ _ _ outcome := outcome = 0 ∨ outcome = 1
  knows _ _ _ _ _ _ _ := False
  manages _ _ _ _ _ _ _ := False

theorem different_allowed_execution_samples_do_not_prove_a_behavior_change :
    alternatives.behavior () 0 false () 0 ∧ alternatives.behavior () 0 true () 1 ∧
      ¬ BehavioralChangeInNewVersionOrEnvironment alternatives () := by
  refine ⟨Or.inl rfl, Or.inr rfl, ?_⟩
  apply BehavioralEvolution.equivalent_behavior_excludes_change
  intro _ _ _ _ _ _
  exact Iff.rfl

def removedCapability : BehavioralEvolution.Model Unit Nat Bool Unit Nat Bool Unit :=
  { alternatives with behavior := fun _ _ snapshot _ outcome => snapshot = false ∧ outcome = 0 }

theorem known_removed_functionality_is_a_behavior_change :
    BehavioralChangeInNewVersionOrEnvironment removedCapability () := by
  refine ⟨True.intro, 0, 1, false, true, (), 0, by decide, ⟨rfl, rfl⟩,
    ⟨rfl, rfl⟩, Or.inl (by decide), Or.inl ⟨⟨rfl, rfl⟩, ?_⟩, Or.inl id⟩
  intro impossible
  cases impossible.1

def harmlessIntegration : ComponentInteraction Unit Nat Unit where
  inScope _ := True
  integrates _ _ _ := True
  independentlyCorrect _ _ := True
  produces _ _ _ _ := True
  correct _ _ _ _ := True

theorem a_439_witness_does_not_supply_incorrect_integrated_behavior :
    BehavioralChangeInNewVersionOrEnvironment removedCapability () ∧
      ¬ ImproperInteraction harmlessIntegration () :=
  ⟨known_removed_functionality_is_a_behavior_change,
    correct_integrations_exclude_435 (fun _ _ _ _ _ => True.intro)⟩

theorem both_original_declarations_are_observed :
    inspect input (some receipt) = .ok evidence := rfl

theorem a_source_change_and_its_result_are_audited :
    execute 9 input (some receipt) history = (.ok true, history ++ [⟨9, .ok true⟩]) := rfl

theorem a_known_manageable_source_change_is_a_bound_negative :
    execute 9 input (some { receipt with known := some true }) history =
      (.ok false, history ++ [⟨9, .ok false⟩]) := rfl

theorem an_absent_receipt_is_not_known_no_change :
    execute 9 input none history =
      (.error .unknownReceipt, history ++ [⟨9, .error .unknownReceipt⟩]) := rfl

theorem unknown_transition_is_not_an_absent_transition :
    execute 9 input (some { receipt with transitioned := none }) history =
      (.error (.unknownObservation .transition), history ++ [⟨9, .error (.unknownObservation .transition)⟩]) := rfl

theorem unknown_knowledge_is_not_a_negative_knowledge_observation :
    execute 9 input (some { receipt with known := none }) history =
      (.error (.unknownObservation .knowledge), history ++ [⟨9, .error (.unknownObservation .knowledge)⟩]) := rfl

theorem unknown_manageability_is_not_known_inability :
    execute 9 input (some { receipt with manageable := none }) history =
      (.error (.unknownObservation .manageability), history ++ [⟨9, .error (.unknownObservation .manageability)⟩]) := rfl

theorem another_partner_cannot_supply_knowledge :
    assess input (some { receipt with partner := "other" }) = .error (.wrongBinding .partner) := rfl

theorem another_initial_revision_is_rejected :
    assess input (some { receipt with before := { receipt.before with
      scope := { receipt.before.scope with revision := "other" } } }) = .error (.wrongBinding .before) := rfl

theorem another_final_environment_is_rejected :
    assess input (some { receipt with after := { receipt.after with environment := "other" } }) =
      .error (.wrongBinding .after) := rfl

theorem an_unsupported_initial_source_is_retained :
    assess { input with before := { input.before with report := { input.before.report with declaration := ⟨0, 0⟩ } } }
      (some receipt) = .error (.source .before (.invalidDeclarationSpan 0 0)) := rfl

theorem an_absent_transition_does_not_bypass_final_source_inspection :
    assess { input with after := { input.after with report := { input.after.report with declaration := ⟨0, 0⟩ } } }
      (some { receipt with transitioned := some false }) =
      .error (.source .after (.invalidDeclarationSpan 0 0)) := rfl

end CWE.BehavioralChangeExamples
