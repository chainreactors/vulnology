import Vulnology.CWE.AuthenticationEntryProtocol

/-! A concrete primary memory-copy weakness around an unchanged credential
verifier. The data region and its adjacent gate word are explicit memory cells.
Bounds errors remain typed results and are never replaced by a default gate. -/
namespace CWE.AuthenticationPrimaryBypassProtocol

open AuthenticationProtocol AuthenticationEntryProtocol

structure CopyState where
  capacity : Nat
  payload : List Nat
  checked : Bool
  deriving DecidableEq

structure Memory where
  data : List Nat
  gate : Nat
  deriving DecidableEq

inductive CopyError where
  | bounds (length capacity : Nat)
  | outsideAllocation (index capacity : Nat)
  deriving DecidableEq

def write (memory : Memory) (index value : Nat) : Except CopyError Memory :=
  if index < memory.data.length then .ok { memory with data := memory.data.set index value }
  else if index = memory.data.length then .ok { memory with gate := value }
  else .error (.outsideAllocation index memory.data.length)

def copy (memory : Memory) (offset : Nat) : List Nat → Except CopyError Memory
  | [] => .ok memory
  | value :: rest => do
    let updated ← write memory offset value
    copy updated (offset + 1) rest

def transfer (memory : Memory) (state : CopyState) : Except CopyError Memory :=
  if state.checked && decide (memory.data.length < state.payload.length)
  then .error (.bounds state.payload.length memory.data.length)
  else copy memory 0 state.payload

structure Result where
  evaluated : Option Attempt
  authentication : AuthenticationOutcome Nat
  copied : Except CopyError Memory

def admission (result : Result) : Except CopyError Bool := do
  let memory ← result.copied
  pure (memory.gate == 1)

def execute (called : Option Attempt) (attempt : Attempt) (state : CopyState) : Result :=
  let check := match called with
    | none => none
    | some evaluated => AuthenticationProtocol.repaired evaluated.request
  let authentication := AuthenticationOutcome.gated attempt.request.claim check
  let initial : Memory := ⟨List.replicate state.capacity 0, if check = some true then 1 else 0⟩
  ⟨called, authentication, transfer initial state⟩

def implemented (attempt : Attempt) (state : CopyState) : Result := execute (some attempt) attempt state

def repaired (attempt : Attempt) (state : CopyState) : Result :=
  execute (some attempt) attempt { state with checked := true }

/-- A primary corruption may redirect execution around the verifier altogether;
no call is explicitly recorded rather than invented as an accepted decision. -/
def skipAfterOverflow (attempt : Attempt) (state : CopyState) : Result :=
  let called := if !state.checked && decide (state.capacity < state.payload.length) then none else some attempt
  execute called attempt state

inductive Cause where
  | copyBoundary
  deriving DecidableEq

def primary (_ : Cause) (state : CopyState) : Prop :=
  state.checked = false ∧ state.capacity < state.payload.length

def repair (_ : Cause) (state : CopyState) : CopyState := { state with checked := true }

def preserves (_ : Cause) (actual restored : CopyState) : Prop :=
  actual.capacity = restored.capacity ∧ actual.payload = restored.payload

theorem copy_preserves_gate (memory : Memory) (offset : Nat) (payload : List Nat)
    (bounded : offset + payload.length ≤ memory.data.length) :
    ∃ updated, copy memory offset payload = .ok updated ∧ updated.gate = memory.gate := by
  induction payload generalizing memory offset with
  | nil => exact ⟨memory, rfl, rfl⟩
  | cons value rest ih =>
    have inside : offset < memory.data.length := by simp only [List.length_cons] at bounded; omega
    let updated : Memory := { memory with data := memory.data.set offset value }
    have restBounded : offset + 1 + rest.length ≤ updated.data.length := by
      simp only [updated, List.length_set]
      simp only [List.length_cons] at bounded
      omega
    rcases ih updated (offset + 1) restBounded with ⟨last, copied, preserved⟩
    refine ⟨last, ?_, preserved⟩
    simp only [copy, write, if_pos inside]
    exact copied

theorem checked_transfer (memory : Memory) (state : CopyState) :
    transfer memory { state with checked := true } = .error (.bounds state.payload.length memory.data.length) ∨
      ∃ updated, transfer memory { state with checked := true } = .ok updated ∧ updated.gate = memory.gate := by
  by_cases bounded : state.payload.length ≤ memory.data.length
  · right
    have h := copy_preserves_gate memory 0 state.payload (by simpa using bounded)
    simpa [transfer, show ¬ memory.data.length < state.payload.length by omega] using h
  · left
    simp [transfer, show memory.data.length < state.payload.length by omega]

theorem checked_admission_requires_gate (memory : Memory) (state : CopyState)
    (admitted : (do
      let updated ← transfer memory { state with checked := true }
      pure (updated.gate == 1)) = (Except.ok true : Except CopyError Bool)) : memory.gate = 1 := by
  rcases checked_transfer memory state with failed | ⟨updated, copied, preserved⟩
  · simp only [failed] at admitted
    cases admitted
  · simp only [copied] at admitted
    change Except.ok (updated.gate == 1) = (Except.ok true : Except CopyError Bool) at admitted
    have equal : updated.gate = 1 := by simpa using Except.ok.inj admitted
    exact preserved.symm.trans equal

theorem repaired_admission_requires_check (attempt : Attempt) (state : CopyState)
    (admitted : admission (repaired attempt state) = .ok true) :
    AuthenticationProtocol.repaired attempt.request = some true := by
  let initial : Memory := ⟨List.replicate state.capacity 0,
    if AuthenticationProtocol.repaired attempt.request = some true then 1 else 0⟩
  have gate : initial.gate = 1 := checked_admission_requires_gate initial state admitted
  by_cases accepted : AuthenticationProtocol.repaired attempt.request = some true
  · exact accepted
  · simp [initial, accepted] at gate

theorem bounded_repaired_admission (attempt : Attempt) (state : CopyState)
    (bounded : state.payload.length ≤ state.capacity) :
    admission (repaired attempt state) = .ok (decide (valid attempt.request)) := by
  let initial : Memory := ⟨List.replicate state.capacity 0,
    if AuthenticationProtocol.repaired attempt.request = some true then 1 else 0⟩
  have inside : ¬ initial.data.length < state.payload.length := by
    simpa [initial] using Nat.not_lt.mpr bounded
  rcases copy_preserves_gate initial 0 state.payload (by simpa [initial] using bounded) with
    ⟨updated, copied, preserved⟩
  have transferred : transfer initial { state with checked := true } = .ok updated := by
    simpa [transfer, inside] using copied
  change (do
    let memory ← transfer initial { state with checked := true }
    pure (memory.gate == 1)) = (Except.ok (decide (valid attempt.request)) : Except CopyError Bool)
  rw [transferred]
  change Except.ok (updated.gate == 1) = (Except.ok (decide (valid attempt.request)) : Except CopyError Bool)
  rw [preserved]
  by_cases supported : valid attempt.request <;> simp [initial, AuthenticationProtocol.repaired, supported]

end CWE.AuthenticationPrimaryBypassProtocol
