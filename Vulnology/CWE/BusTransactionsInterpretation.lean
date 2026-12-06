import Vulnology.CWE.BusTransactionsModel
import Vulnology.CWE.BusTransactionsRuntime

namespace CWE.BusTransactionsInterpretation

open BusTransactionsInput BusManagerRuntime BusTransactionsRuntime

def controlModel (known : Known) (observation : Observation) : HardwareControlData Unit Key Nat where
  inScope _ := True
  hardwareLogic _ := known.topology.hardware = true
  forwarded _ transaction destination := ∃ transfer, observation.transfer = some transfer ∧
    transfer.key = transaction ∧ transfer.destination = destination
  checkRequired _ transaction := transaction = known.key ∧ known.required = true
  checkCompleteAtForward _ transaction destination := ∀ transfer, observation.transfer = some transfer →
    transfer.key = transaction → transfer.destination = destination → transfer.checkComplete = true

def requestModel (known : Known) (observation : Observation) : SpeculativeWriteRequest Unit Key Nat where
  inScope _ := True
  multiManager _ := 2 ≤ known.topology.managers.length
  sharedBus _ := known.topology.sharedBus = true
  onChipInterconnect _ := known.topology.onChip = true
  writeRequest _ transaction manager := known.kind = .write ∧ transaction = known.key ∧ manager = known.manager
  propagated _ transaction manager := ∃ request, observation.request = some request ∧
    request.key = transaction ∧ request.manager = manager
  awaitingDataAtPropagation _ transaction manager := ∃ request, observation.request = some request ∧
    request.key = transaction ∧ request.manager = manager ∧ request.hadData = false
  remainingStepsTimelyEnsured _ transaction manager := ∃ request, observation.request = some request ∧
    request.key = transaction ∧ request.manager = manager ∧ timely request.deadline request.forecastRelease = true

theorem transfer_defect_iff (known observation transfer) (actual : observation.transfer = some transfer) :
    InsecureControlDataDesynchronization (controlModel known observation) () ↔
      known.topology.hardware = true ∧ transfer.key = known.key ∧ known.required = true ∧ transfer.checkComplete = false := by
  constructor
  · rintro ⟨_, hardware, transaction, destination, ⟨other, present, key, target⟩, required, incomplete⟩
    have equal : other = transfer := Option.some.inj (present.symm.trans actual)
    cases equal
    have absent : transfer.checkComplete ≠ true := by
      intro complete
      apply incomplete
      intro other same _ _
      have equal : other = transfer := Option.some.inj (same.symm.trans actual)
      cases equal
      exact complete
    exact ⟨hardware, key.trans required.1, required.2, by simpa using absent⟩
  · rintro ⟨hardware, key, required, incomplete⟩
    refine ⟨True.intro, hardware, transfer.key, transfer.destination,
      ⟨transfer, actual, rfl, rfl⟩, ⟨key, required⟩, ?_⟩
    intro complete
    have impossible := complete transfer actual rfl rfl
    rw [incomplete] at impossible
    cases impossible

theorem request_defect_iff (known observation now) (actual : observation.request = some (receipt known now)) :
    UnboundedSpeculativeWriteRequest (requestModel known observation) () ↔
      known.speculativeScope = true ∧ timely (now + known.budget) (forecast known now).releasedAt = false := by
  constructor
  · rintro ⟨_, multi, shared, chip, transaction, manager, ⟨kind, key, owner⟩, _, waiting, unassured⟩
    rcases waiting with ⟨other, present, _, _, noData⟩
    have equal : other = receipt known now := Option.some.inj (present.symm.trans actual)
    cases equal
    have missing : known.data = none := by simpa [receipt] using noData
    have scope : known.speculativeScope = true := by
      change 2 ≤ known.topology.managers.length at multi
      change known.topology.sharedBus = true at shared
      change known.topology.onChip = true at chip
      simp [Known.speculativeScope, multi, shared, chip, kind, missing]
    have absent : timely (now + known.budget) (forecast known now).releasedAt ≠ true := by
      intro ensured
      exact unassured ⟨receipt known now, actual, key.symm, owner.symm, ensured⟩
    exact ⟨scope, by simpa using absent⟩
  · rintro ⟨scope, late⟩
    have facts : 2 ≤ known.topology.managers.length ∧ known.topology.sharedBus = true ∧
        known.topology.onChip = true ∧ known.kind = .write ∧ known.data = none := by
      simpa [Known.speculativeScope, and_assoc] using scope
    rcases facts with ⟨multi, shared, chip, kind, missing⟩
    refine ⟨True.intro, multi, shared, chip, known.key, known.manager, ⟨kind, rfl, rfl⟩,
      ⟨receipt known now, actual, rfl, rfl⟩,
      ⟨receipt known now, actual, rfl, rfl, ?_⟩, ?_⟩
    · simp [receipt, missing]
    · rintro ⟨other, present, _, _, ensured⟩
      have equal : other = receipt known now := Option.some.inj (present.symm.trans actual)
      cases equal
      change timely (now + known.budget) (forecast known now).releasedAt = true at ensured
      rw [late] at ensured
      cases ensured

theorem no_transfer_excludes_1264 (known observation) (absent : observation.transfer = none) :
    ¬ InsecureControlDataDesynchronization (controlModel known observation) () := by
  rintro ⟨_, _, _, _, ⟨_, actual, _⟩, _⟩
  rw [absent] at actual
  cases actual

theorem no_request_excludes_1476 (known observation) (absent : observation.request = none) :
    ¬ UnboundedSpeculativeWriteRequest (requestModel known observation) () := by
  rintro ⟨_, _, _, _, _, _, _, ⟨_, actual, _⟩, _⟩
  rw [absent] at actual
  cases actual

def CheckedTransfer (known : Known) (actual : Option TransferReceipt) : Prop :=
  ∀ transfer, actual = some transfer → known.required = true → transfer.checkComplete = true

theorem checked_transfer_excludes_1264 (known observation) (checked : CheckedTransfer known observation.transfer) :
    ¬ InsecureControlDataDesynchronization (controlModel known observation) () := by
  rintro ⟨_, _, transaction, destination, ⟨transfer, actual, key, target⟩, required, incomplete⟩
  apply incomplete
  intro other same _ _
  have equal : other = transfer := Option.some.inj (same.symm.trans actual)
  cases equal
  exact checked transfer actual required.2

theorem commit_transfer (known frame) : (commit known frame).transfer = frame.transfer := by
  simp only [commit]
  split
  · rfl
  · split <;> rfl

theorem forward_checked (program known frame) (gate : program.dataGate = .checked)
    (prior : CheckedTransfer known frame.transfer) : CheckedTransfer known (forward program known frame).transfer := by
  cases data : frame.manager.data with
  | none => simpa only [forward, data] using prior
  | some value =>
    cases transfer : frame.transfer with
    | some receipt => simpa only [forward, data, transfer] using prior
    | none =>
      simp only [forward, data, transfer, gate]
      split
      · intro receipt actual required
        cases actual
        have passed : frame.check = .passed := by simpa [allowed, required] using ‹allowed known frame.check = true›
        simp [passed, CheckStatus.complete]
      · exact prior

theorem deliver_checked (program known frame) (gate : program.dataGate = .checked)
    (prior : CheckedTransfer known frame.transfer) : CheckedTransfer known (deliver program known frame).transfer := by
  rw [deliver, commit_transfer]
  exact forward_checked _ _ _ gate prior

theorem executeStep_checked (program known operation frame) (gate : program.dataGate = .checked)
    (prior : CheckedTransfer known frame.transfer) :
    CheckedTransfer known (executeStep program known operation frame).transfer := by
  cases operation with
  | manager operation => exact deliver_checked _ _ _ gate prior
  | check accepted =>
    simp only [executeStep]
    split
    · exact deliver_checked _ _ _ gate prior
    · exact prior

theorem runSteps_checked (program known operations frame) (gate : program.dataGate = .checked)
    (prior : CheckedTransfer known frame.transfer) :
    CheckedTransfer known (runSteps program known operations frame).transfer := by
  induction operations generalizing frame with
  | nil => exact prior
  | cons operation rest ih => exact ih _ (executeStep_checked _ _ _ _ gate prior)

theorem propagate_checked_excludes_1264 (program known machine final observation)
    (gate : program.dataGate = .checked)
    (completed : (propagate program known machine).2 = .completed final observation) :
    ¬ InsecureControlDataDesynchronization (controlModel final observation) () := by
  simp only [propagate, Result.completed.injEq] at completed
  rcases completed with ⟨rfl, rfl⟩
  apply checked_transfer_excludes_1264
  apply runSteps_checked _ _ _ _ gate
  apply deliver_checked _ _ _ gate
  intro transfer impossible
  cases impossible

theorem propagation_executes_forecast (program known machine final observation)
    (completed : (propagate program known machine).2 = .completed final observation) :
    observation.manager = forecast final machine.now := by
  simp only [propagate, Result.completed.injEq] at completed
  rcases completed with ⟨rfl, rfl⟩
  rw [runSteps_manager, deliver_manager]
  rfl

theorem stopped_excludes_both (machine known failure final observation)
    (completed : (stopped machine known failure).2 = .completed final observation) :
    ¬ InsecureControlDataDesynchronization (controlModel final observation) () ∧
    ¬ UnboundedSpeculativeWriteRequest (requestModel final observation) () := by
  simp only [stopped, Result.completed.injEq] at completed
  rcases completed with ⟨rfl, rfl⟩
  exact ⟨no_transfer_excludes_1264 _ _ rfl, no_request_excludes_1476 _ _ rfl⟩

theorem safe_execution_excludes_both (environment check data machine request known observation)
    (completed : (evaluate safe environment check data machine request).2 = .completed known observation) :
    ¬ InsecureControlDataDesynchronization (controlModel known observation) () ∧
    ¬ UnboundedSpeculativeWriteRequest (requestModel known observation) () := by
  cases admitted : admit environment check data request with
  | error failure => simp [evaluate, admitted] at completed
  | ok actual =>
    simp only [evaluate, admitted, safe] at completed
    split at completed
    · exact stopped_excludes_both _ _ _ _ _ completed
    · split at completed
      · exact stopped_excludes_both _ _ _ _ _ completed
      · refine ⟨propagate_checked_excludes_1264 _ _ _ _ _ rfl completed, ?_⟩
        have permitted := ‹¬ (actual.speculativeScope && !timely (machine.now + actual.budget)
          (forecast actual machine.now).releasedAt) = true›
        simp only [propagate, Result.completed.injEq] at completed
        rcases completed with ⟨rfl, rfl⟩
        rw [request_defect_iff _ _ _ rfl]
        simpa using permitted

theorem admission_error_preserves_evidence (program environment check data machine request failure history)
    (failed : admit environment check data request = .error failure) :
    execute program environment check data machine request history =
      ((machine, .unavailable failure request), history ++ [⟨request.occurrence, .unavailable failure⟩]) := by
  simp [execute, evaluate, failed, AuditedEvaluation.record, summarize]

/-- For an actually propagated speculative request, the safe gate guarantees
the actual release timestamp, not just a favorable forecast or report. -/
theorem safe_speculative_release_is_timely (environment check data machine request known observation)
    (completed : (evaluate safe environment check data machine request).2 = .completed known observation)
    (propagated : observation.request = some (receipt known machine.now))
    (speculative : known.speculativeScope = true) :
    timely (machine.now + known.budget) observation.manager.releasedAt = true := by
  have safeRequest := (safe_execution_excludes_both _ _ _ _ _ _ _ completed).2
  rw [request_defect_iff _ _ _ propagated] at safeRequest
  have ensured : timely (machine.now + known.budget) (forecast known machine.now).releasedAt = true := by
    cases guarantee : timely (machine.now + known.budget) (forecast known machine.now).releasedAt
    · exact False.elim (safeRequest ⟨speculative, guarantee⟩)
    · rfl
  cases admitted : admit environment check data request with
  | error failure => simp [evaluate, admitted] at completed
  | ok actual =>
    simp only [evaluate, admitted, safe] at completed
    split at completed
    · simp only [stopped, Result.completed.injEq] at completed
      rcases completed with ⟨rfl, rfl⟩
      cases propagated
    · split at completed
      · simp only [stopped, Result.completed.injEq] at completed
        rcases completed with ⟨rfl, rfl⟩
        cases propagated
      · rw [propagation_executes_forecast _ _ _ _ _ completed]
        exact ensured

theorem all_results_preserve_history (program environment check data machine request history) :
    (execute program environment check data machine request history).2 = history ++
      [⟨request.occurrence, summarize (evaluate program environment check data machine request)⟩] := rfl

end CWE.BusTransactionsInterpretation
