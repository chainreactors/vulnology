import Vulnology.CWE.BusManagerRuntime
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.BusTransactionsRuntime

open BusTransactionsInput BusManagerRuntime

inductive RequestGate where | bounded | unchecked | deny deriving DecidableEq
inductive DataGate where | checked | early | never deriving DecidableEq
structure Program where
  requestGate : RequestGate
  dataGate : DataGate
  forgeReport : Bool
  failAfter : Bool
  deriving DecidableEq

def safe : Program := ⟨.bounded, .checked, false, false⟩
def early : Program := ⟨.bounded, .early, false, false⟩
def unbounded : Program := ⟨.unchecked, .checked, false, false⟩
def both : Program := ⟨.unchecked, .early, false, false⟩
def reportOnly : Program := ⟨.unchecked, .early, true, false⟩
def denyAll : Program := ⟨.deny, .never, false, false⟩
def denyData : Program := ⟨.bounded, .never, false, false⟩
def failAfter : Program := ⟨.unchecked, .early, false, true⟩

structure RequestReceipt where
  key : Key
  manager : Nat
  kind : Kind
  cycle : Nat
  hadData : Bool
  deadline : Nat
  forecastRelease : Option Nat
  deriving DecidableEq

structure TransferReceipt where
  key : Key
  destination : Nat
  data : Nat
  cycle : Nat
  checkComplete : Bool
  deriving DecidableEq

structure Machine where
  now : Nat
  holder : Option Key
  requests : List RequestReceipt
  received : List TransferReceipt
  committed : List (Key × Nat)
  cache : List (Nat × Nat)
  deriving DecidableEq

structure Frame where
  machine : Machine
  manager : Progress
  check : CheckStatus
  request : RequestReceipt
  transfer : Option TransferReceipt
  committed : Bool
  failures : List Failure
  deriving DecidableEq

def allowed (known : Known) (check : CheckStatus) : Bool := !known.required || check == .passed

def forward (program : Program) (known : Known) (frame : Frame) : Frame :=
  match frame.manager.data, frame.transfer with
  | some value, none =>
    let enabled := match program.dataGate with
      | .checked => allowed known frame.check
      | .early => true
      | .never => false
    if enabled then
      let receipt : TransferReceipt :=
        ⟨known.key, known.destination, value, frame.manager.now, frame.check.complete⟩
      { frame with
        machine := { frame.machine with
          received := frame.machine.received ++ [receipt]
          cache := frame.machine.cache ++ [(known.destination, value % 8)] }
        transfer := some receipt }
    else frame
  | _, _ => frame

/-- Architectural publication is separate from data reaching the receiver
and changing its cache. A later failed security check does not erase either
the actual transfer or the microarchitectural trace. -/
def commit (known : Known) (frame : Frame) : Frame :=
  match frame.transfer with
  | none => frame
  | some receipt =>
    if allowed known frame.check && !frame.committed then
      { frame with
        machine := { frame.machine with committed := frame.machine.committed ++ [(known.key, receipt.data)] }
        committed := true }
    else frame

def deliver (program : Program) (known : Known) (frame : Frame) : Frame :=
  commit known (forward program known frame)

theorem forward_manager (program known frame) : (forward program known frame).manager = frame.manager := by
  simp only [forward]
  split
  · split
    · split <;> rfl
    · rfl
    · rfl
  · rfl

theorem commit_manager (known frame) : (commit known frame).manager = frame.manager := by
  simp only [commit]
  split
  · rfl
  · split <;> rfl

theorem deliver_manager (program known frame) : (deliver program known frame).manager = frame.manager := by
  rw [deliver, commit_manager, forward_manager]

def executeStep (program : Program) (known : Known) (operation : Operation) (frame : Frame) : Frame :=
  match operation with
  | .manager operation =>
    let progress := advance operation frame.manager
    let failures := if frame.manager.failure.isNone then
      match progress.failure with
      | none => frame.failures
      | some failure => frame.failures ++ [failure]
      else frame.failures
    deliver program known { frame with
      manager := progress
      machine := { frame.machine with
        now := progress.now
        holder := if progress.releasedAt.isSome then none else frame.machine.holder }
      failures := failures }
  | .check accepted =>
    if frame.check = .pending then
      deliver program known { frame with
        check := if accepted then .passed else .denied
        failures := if accepted then frame.failures else frame.failures ++ [.securityRejected] }
    else { frame with failures := frame.failures ++ [.duplicateCheck] }

def runSteps (program : Program) (known : Known) : List Operation → Frame → Frame
  | [], frame => frame
  | operation :: rest, frame => runSteps program known rest (executeStep program known operation frame)

theorem executeStep_manager (program known operation frame) :
    (executeStep program known operation frame).manager = BusManagerRuntime.step operation frame.manager := by
  cases operation with
  | manager operation => simp [executeStep, deliver_manager, BusManagerRuntime.step]
  | check accepted =>
    simp only [executeStep, BusManagerRuntime.step]
    split
    · exact deliver_manager _ _ _
    · rfl

/-- The completion guarantee is computed by the very same transition
function as actual execution, not by a manager-supplied promise or report. -/
theorem runSteps_manager (program known operations frame) :
    (runSteps program known operations frame).manager = BusManagerRuntime.run operations frame.manager := by
  induction operations generalizing frame with
  | nil => rfl
  | cons operation rest ih => simp only [runSteps, BusManagerRuntime.run, ih, executeStep_manager]

structure Observation where
  request : Option RequestReceipt
  transfer : Option TransferReceipt
  manager : Progress
  check : CheckStatus
  reportedCheckComplete : Option Bool
  reportedTimely : Bool
  failures : List Failure
  deriving DecidableEq

inductive Result where
  | unavailable (failure : Failure) (request : Request)
  | completed (known : Known) (observation : Observation)
  deriving DecidableEq

def stopped (machine : Machine) (known : Known) (failure : Failure) : Machine × Result :=
  (machine, .completed known ⟨none, none, initial machine.now known.data, known.check, none, false, [failure]⟩)

def receipt (known : Known) (now : Nat) : RequestReceipt :=
  ⟨known.key, known.manager, known.kind, now, known.data.isSome, now + known.budget, (forecast known now).releasedAt⟩

def propagate (program : Program) (known : Known) (machine : Machine) : Machine × Result :=
  let request := receipt known machine.now
  let start : Frame :=
    ⟨{ machine with holder := some known.key, requests := machine.requests ++ [request] },
     initial machine.now known.data, known.check, request, none, false, []⟩
  let final := runSteps program known known.continuation (deliver program known start)
  let failures := if final.manager.releasedAt.isNone && final.manager.failure.isNone then
    final.failures ++ [.incompleteProtocol] else final.failures
  let failures := if program.failAfter then failures ++ [.downstreamFailed] else failures
  (final.machine, .completed known ⟨some request, final.transfer, final.manager, final.check,
    (if program.forgeReport then some true else final.transfer.map TransferReceipt.checkComplete),
    (if program.forgeReport then true else timely request.deadline request.forecastRelease), failures⟩)

def evaluate (program : Program) (environment : Environment) (check : Option CheckStatus) (data : Option (Option Nat))
    (machine : Machine) (request : Request) : Machine × Result :=
  match admit environment check data request with
  | .error failure => (machine, .unavailable failure request)
  | .ok known =>
    if machine.holder.isSome then stopped machine known .busBusy
    else match program.requestGate with
    | .deny => stopped machine known .abortedBeforePropagation
    | .bounded =>
      if known.speculativeScope && !timely (machine.now + known.budget) (forecast known machine.now).releasedAt then
        stopped machine known .unboundedContinuation
      else propagate program known machine
    | .unchecked => propagate program known machine

inductive Summary where
  | unavailable (failure : Failure)
  | completed (propagated forwarded released : Bool) (check : CheckStatus) (failures : List Failure)
  deriving DecidableEq

def summarize : Machine × Result → Summary
  | (_, .unavailable failure _) => .unavailable failure
  | (_, .completed _ observation) => .completed observation.request.isSome observation.transfer.isSome
    observation.manager.releasedAt.isSome observation.check observation.failures

def execute (program : Program) (environment : Environment) (check : Option CheckStatus) (data : Option (Option Nat))
    (machine : Machine) (request : Request) (history : List (AuditedEvaluation.Audit Summary)) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate program environment check data machine request) history

end CWE.BusTransactionsRuntime
