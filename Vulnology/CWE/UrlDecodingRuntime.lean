import Vulnology.CWE.UrlByteCodec
import Vulnology.CWE.DecodingOccurrencesModel
import Vulnology.CWE.ControlAuditRuntime

/-! A finite decoder instruction language. References read either an original
field or an already completed decoder occurrence. Original identity is carried
through those real reads; layer and dialect belong to the approved instruction.
Failures retain the exact successful prefix and stop before the next command.
Audit contains identifiers, counts and reasons, never source/output bytes. -/
namespace CWE.UrlDecodingRuntime

open UrlByteCodec

structure Source where
  origin : Nat
  bytes : List Nat
  deriving DecidableEq

inductive Reference where
  | original (index : Nat) | decoded (index : Nat)
  deriving DecidableEq

structure Command where
  source : Reference
  layer : Nat
  dialect : Option Dialect
  deriving DecidableEq

structure Event where
  occurrence : Nat
  source : Reference
  origin : Nat
  layer : Nat
  dialect : Dialect
  input : List Nat
  output : List Nat
  deriving DecidableEq

inductive Failure where
  | unknownSources | missingOriginal (index : Nat) | missingDecoded (index : Nat)
  | codec (reason : UrlByteCodec.Failure)
  deriving DecidableEq

structure Execution where
  events : List Event
  failure : Option (Nat × Failure)
  deriving DecidableEq

inductive Input where
  | known (source : Source) | error (reason : Failure)
  deriving DecidableEq

def resolve (sources : List Source) (events : List Event) : Reference → Input
  | .original index => match sources[index]? with
    | none => .error (.missingOriginal index)
    | some source => .known source
  | .decoded index => match events[index]? with
    | none => .error (.missingDecoded index)
    | some event => .known ⟨event.origin, event.output⟩

def step (sources : List Source) (command : Command) (execution : Execution) : Execution :=
  match execution.failure with
  | some _ => execution
  | none =>
    let index := execution.events.length
    match resolve sources execution.events command.source with
    | .error reason => ⟨execution.events, some (index, reason)⟩
    | .known source =>
      match command.dialect with
      | none => ⟨execution.events, some (index, .codec .unknownDialect)⟩
      | some dialect => match decode dialect source.bytes with
        | .error reason => ⟨execution.events, some (index, .codec reason)⟩
        | .ok output => ⟨execution.events ++
            [⟨index, command.source, source.origin, command.layer, dialect, source.bytes, output⟩], none⟩

def sequence (sources : List Source) : List Command → Execution → Execution
  | [], execution => execution
  | command :: rest, execution =>
    let next := step sources command execution
    match next.failure with
    | some _ => next
    | none => sequence sources rest next

def run (program : List Command) (sources : Option (List Source)) : Execution :=
  match sources with
  | none => ⟨[], some (0, .unknownSources)⟩
  | some known => sequence known program ⟨[], none⟩

structure Summary where
  completed : Nat
  failure : Option (Nat × Failure)
  deriving DecidableEq

abbrev Audit := AuditedEvaluation.Audit Summary

def summarize (execution : Execution) : Summary := ⟨execution.events.length, execution.failure⟩

def execute (operation : Option (List Source) → Execution) (occurrence : Nat)
    (sources : Option (List Source)) (history : List Audit) : Execution × List Audit :=
  AuditedEvaluation.record summarize occurrence (operation sources) history

def model (execution : Execution) : DecodingOccurrences Event Nat Nat Dialect (List Nat) where
  decoding := {
    inScope := fun event => event ∈ execution.events
    input := Event.input
    output := Event.output
    performed := fun event input output => event ∈ execution.events ∧ input = event.input ∧ output = event.output
    required := fun event output => Decodes event.dialect event.input output }
  origin := Event.origin
  layer := Event.layer
  scheme := Event.dialect

def Valid (execution : Execution) : Prop :=
  ∀ event ∈ execution.events, Decodes event.dialect event.input event.output

theorem step_valid {sources command execution} (valid : Valid execution) :
    Valid (step sources command execution) := by
  unfold step
  split
  · exact valid
  · split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · rename_i source _ dialect _ output actual
          intro event member
          simp only [List.mem_append, List.mem_singleton] at member
          rcases member with old | same
          · exact valid event old
          · subst event
            exact decode_sound actual

theorem sequence_valid {sources commands execution} (valid : Valid execution) :
    Valid (sequence sources commands execution) := by
  induction commands generalizing execution with
  | nil => exact valid
  | cons command rest induction =>
    simp only [sequence]
    split
    · exact step_valid valid
    · exact induction (step_valid valid)

theorem run_valid (program sources) : Valid (run program sources) := by
  cases sources with
  | none => simp [run, Valid]
  | some known => exact sequence_valid (by simp [Valid])

theorem halted_step_preserves_everything {sources command execution}
    (halted : execution.failure ≠ none) : step sources command execution = execution := by
  unfold step
  split
  · rfl
  · contradiction

theorem legal_step_available {sources command execution source dialect output}
    (running : execution.failure = none)
    (found : resolve sources execution.events command.source = .known source)
    (known : command.dialect = some dialect)
    (decoded : decode dialect source.bytes = .ok output) :
    step sources command execution =
      ⟨execution.events ++ [⟨execution.events.length, command.source, source.origin,
        command.layer, dialect, source.bytes, output⟩], none⟩ := by
  simp [step, running, found, known, decoded]

end CWE.UrlDecodingRuntime
