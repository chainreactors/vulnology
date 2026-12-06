import Vulnology.CWE.DataPropagationModel
import Vulnology.CWE.DataPropagationRuntime

namespace CWE.DataPropagationInterpretation

open DataPropagationInput DataPropagationRuntime

/-- Items retain the approved requirement identity and metadata. Actual
provision still requires their field AND value in the real recipient payload;
a field name alone, a report, or a receiver's later success is insufficient. -/
def model (known : Known) (observation : Observation) : DataStatePropagation Unit Key Item where
  inScope _ := True
  receiver _ := known.key
  passesControl _ receiver := ∃ receipt, observation.actual = some receipt ∧
    receipt.receiver = receiver ∧ receipt.kind = .control
  transitionsState _ receiver := ∃ receipt, observation.actual = some receipt ∧
    receipt.receiver = receiver ∧ receipt.kind = .transition
  securityCritical _ item := item.rule.critical = true
  needed _ receiver item := receiver = known.key ∧ item ∈ known.requirements ∧ item.rule.needed = true
  provided _ receiver item := ∃ receipt, observation.actual = some receipt ∧
    receipt.receiver = receiver ∧ item.cell ∈ receipt.payload

theorem no_receipt_excludes_1475 (known report failure) :
    ¬ IncompleteDataStatePropagation (model known ⟨none, report, failure⟩) () := by
  rintro ⟨_, active, _⟩
  rcases active with ⟨_, impossible, _⟩ | ⟨_, impossible, _⟩ <;> cases impossible

theorem complete_receipts_exclude_1475 (known observation)
    (complete : ∀ receipt, observation.actual = some receipt → known.Complete receipt.payload) :
    ¬ IncompleteDataStatePropagation (model known observation) () := by
  rintro ⟨_, active, item, critical, needed, missing⟩
  have receiptExists : ∃ receipt, observation.actual = some receipt ∧ receipt.receiver = known.key := by
    rcases active with ⟨receipt, actual, receiver, _⟩ | ⟨receipt, actual, receiver, _⟩ <;>
      exact ⟨receipt, actual, receiver⟩
  rcases receiptExists with ⟨receipt, actual, receiver⟩
  exact missing ⟨receipt, actual, receiver, complete receipt actual item needed.2.1 needed.2.2 critical⟩

theorem receipt_defect_iff (known kind payload report failure) :
    IncompleteDataStatePropagation (model known ⟨some ⟨kind, known.key, payload⟩, report, failure⟩) () ↔
      ¬ known.Complete payload := by
  constructor
  · intro defect complete
    apply complete_receipts_exclude_1475 known _ ?_ defect
    intro receipt actual
    cases actual
    exact complete
  · intro incomplete
    classical
    have missing : ∃ item ∈ known.requirements,
        item.rule.needed = true ∧ item.rule.critical = true ∧ item.cell ∉ payload := by
      apply Classical.byContradiction
      intro absent
      apply incomplete
      intro item present needed critical
      apply Classical.byContradiction
      intro missingCell
      exact absent ⟨item, present, needed, critical, missingCell⟩
    rcases missing with ⟨item, present, needed, critical, absent⟩
    refine ⟨True.intro, ?_, item, critical, ⟨rfl, present, needed⟩, ?_⟩
    · cases kind with
      | control => exact Or.inl ⟨_, rfl, rfl, rfl⟩
      | transition => exact Or.inr ⟨_, rfl, rfl, rfl⟩
    · rintro ⟨receipt, actual, _, provided⟩
      cases actual
      exact absent provided

theorem complete_receive_excludes_1475 (machine known payload report failAfter final observation)
    (complete : known.Complete payload)
    (completed : (receive machine known payload report failAfter).2 = .completed final observation) :
    ¬ IncompleteDataStatePropagation (model final observation) () := by
  cases target : known.key.2.1 with
  | component id =>
    simp [receive, target] at completed
    rcases completed with ⟨rfl, rfl⟩
    apply complete_receipts_exclude_1475
    intro receipt actual
    cases actual
    exact complete
  | function id =>
    simp [receive, target] at completed
    rcases completed with ⟨rfl, rfl⟩
    apply complete_receipts_exclude_1475
    intro receipt actual
    cases actual
    exact complete
  | state phase =>
    simp [receive, target] at completed
    rcases completed with ⟨rfl, rfl⟩
    apply complete_receipts_exclude_1475
    intro receipt actual
    cases actual
    exact complete

theorem checked_execution_excludes_1475 (environment source machine request known observation)
    (completed : (evaluate .checked environment source machine request).2 = .completed known observation) :
    ¬ IncompleteDataStatePropagation (model known observation) () := by
  cases admitted : admit environment source request with
  | error failure => simp [evaluate, admitted] at completed
  | ok actual =>
    by_cases complete : actual.Complete actual.source
    · simp [evaluate, admitted, complete] at completed
      exact complete_receive_excludes_1475 _ _ _ _ _ _ _ complete completed
    · simp [evaluate, admitted, complete, stopped] at completed
      rcases completed with ⟨rfl, rfl⟩
      exact no_receipt_excludes_1475 _ _ _

theorem checked_complete_execution (environment source machine request known)
    (admitted : admit environment source request = .ok known) (complete : known.Complete known.source) :
    evaluate .checked environment source machine request = receive machine known known.source known.source false := by
  simp [evaluate, admitted, complete]

theorem checked_call_preserves_availability (environment source machine request known target)
    (admitted : admit environment source request = .ok known) (complete : known.Complete known.source)
    (control : known.key.2.1 = .component target ∨ known.key.2.1 = .function target) :
    (evaluate .checked environment source machine request).1.calls = machine.calls ++ [(known.key, known.source)] := by
  rw [checked_complete_execution _ _ _ _ _ admitted complete]
  rcases control with component | function <;> simp [receive, *]

theorem checked_transition_preserves_availability (environment source machine request known phase)
    (admitted : admit environment source request = .ok known) (complete : known.Complete known.source)
    (transition : known.key.2.1 = .state phase) :
    (evaluate .checked environment source machine request).1.phase = phase ∧
      (evaluate .checked environment source machine request).1.transitions =
        machine.transitions ++ [(machine.phase, phase, known.source)] := by
  rw [checked_complete_execution _ _ _ _ _ admitted complete]
  simp [receive, transition]

theorem admission_error_preserves_evidence (program environment source machine request failure history)
    (failed : admit environment source request = .error failure) :
    execute program environment source machine request history =
      ((machine, .unavailable failure request), history ++ [⟨request.occurrence, .unavailable failure⟩]) := by
  simp [execute, evaluate, failed, AuditedEvaluation.record, summarize]

end CWE.DataPropagationInterpretation
