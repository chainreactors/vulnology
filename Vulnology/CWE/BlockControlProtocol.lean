import Vulnology.CWE.ControlFlowImplementation
import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.ControlAuditRuntime

/-! Closed single-if block language over mathematical Nat state. Unbraced
single-statement bodies are an explicitly supported grammar rule. Missing or
malformed data is an error; it never becomes a default statement/state. -/
namespace CWE.BlockControlProtocol

inductive Statement where
  | increment (identity : Nat) | reset | noop
  deriving DecidableEq

inductive Token where
  | ifGuard | openBlock | closeBlock | statement (value : Statement) | unknown
  deriving DecidableEq

inductive Failure where
  | missingSource | missingStatement | unexpectedToken | unclosedBlock
  | missingGuard | missingState | notBlock | denied
  deriving DecidableEq

structure Parsed where
  body : List Statement
  tail : List Statement
  explicit : Bool
  deriving DecidableEq

def plain : List Token → Except Failure (List Statement)
  | [] => .ok []
  | .statement statement :: rest => do pure (statement :: (← plain rest))
  | _ => .error .unexpectedToken

def enclosed : List Token → Except Failure Parsed
  | [] => .error .unclosedBlock
  | .closeBlock :: rest => do pure ⟨[], ← plain rest, true⟩
  | .statement statement :: rest => do
    let block ← enclosed rest
    pure { block with body := statement :: block.body }
  | _ => .error .unexpectedToken

def parse : List Token → Except Failure Parsed
  | .ifGuard :: .openBlock :: rest => enclosed rest
  | .ifGuard :: .statement statement :: rest => do pure ⟨[statement], ← plain rest, false⟩
  | [.ifGuard] => .error .missingStatement
  | _ => .error .unexpectedToken

def step : Statement → Nat → Nat
  | .increment _, counter => counter + 1
  | .reset, _ => 0
  | .noop, counter => counter

def sequence : List Statement → Nat → Nat
  | [], counter => counter
  | statement :: rest, counter => sequence rest (step statement counter)

def Step (before : Nat) (statement : Statement) (after : Nat) : Prop := after = step statement before

theorem sequence_runs (statements : List Statement) (before : Nat) :
    TransitionSystem.Runs Step before statements (sequence statements before) := by
  induction statements generalizing before with
  | nil => exact .nil _
  | cons statement rest ih => exact .cons rfl (ih _)

inductive Path where
  | taken | notTaken | straight
  deriving DecidableEq

structure Event where
  path : Path
  statements : List Statement
  after : Nat
  deriving DecidableEq

def runParsed (parsed : Parsed) (guard : Bool) (before : Nat) : Event :=
  let statements := (if guard then parsed.body else []) ++ parsed.tail
  ⟨if guard then .taken else .notTaken, statements, sequence statements before⟩

inductive Algorithm where
  | guardedBlock | preserveState
  deriving DecidableEq

structure Environment where
  intended : List Statement
  algorithm : Algorithm
  deriving DecidableEq

def first : Statement := .increment 0
def second : Statement := .increment 1
def approved : Environment := ⟨[first, second], .guardedBlock⟩
def single : Environment := ⟨[first], .guardedBlock⟩
def identity : Environment := ⟨[], .preserveState⟩

/-- Complete post-state semantics of the approved algorithm in this one-cell
language. It is independent of missing-brace and precedence classifications. -/
def reference (environment : Environment) (guard : Bool) (before : Nat) : Nat :=
  match environment.algorithm with
  | .guardedBlock => sequence (if guard then environment.intended else []) before
  | .preserveState => before

structure Request where
  occurrence : Nat
  guard : Option Bool
  counter : Option Nat
  deriving DecidableEq

inductive Program where
  | block (source : Option (List Token))
  | deadBlock (source : Option (List Token))
  | reset | constant (value : Nat) | reject
  deriving DecidableEq

def sourceParse : Program → Except Failure Parsed
  | .block none | .deadBlock none => .error .missingSource
  | .block (some tokens) | .deadBlock (some tokens) => parse tokens
  | _ => .error .notBlock

inductive Evaluation where
  | ran (event : Event) | returned (value : Nat) | skipped | error (reason : Failure)
  deriving DecidableEq

def runBlock (parsed : Parsed) (request : Request) : Evaluation :=
  match request.guard with
  | none => .error .missingGuard
  | some guard => match request.counter with
    | none => .error .missingState
    | some before => .ran (runParsed parsed guard before)

def evaluate (program : Program) (request : Request) : Evaluation :=
  match program with
  | .constant value => .returned value
  | .reject => .error .denied
  | .reset => match request.counter with
    | none => .error .missingState
    | some before => .ran ⟨.straight, [.reset], step .reset before⟩
  | .block _ => match sourceParse program with
    | .error reason => .error reason
    | .ok parsed => runBlock parsed request
  | .deadBlock _ => match sourceParse program with
    | .error reason => .error reason
    | .ok _ => .skipped

inductive Reporting where
  | exact | erase | forge (path : Path)
  deriving DecidableEq

structure Output where
  result : Evaluation
  reportedPath : Option Path
  deriving DecidableEq

def actualPath : Evaluation → Option Path
  | .ran event => some event.path
  | _ => none

def present (reporting : Reporting) (evaluation : Evaluation) : Output :=
  ⟨evaluation, match reporting with
    | .exact => actualPath evaluation
    | .erase => none
    | .forge path => some path⟩

inductive Summary where
  | ran (path : Path) (statementCount : Nat) | returned | skipped | error (reason : Failure)
  deriving DecidableEq

def summary (output : Output) : Summary :=
  match output.result with
  | .ran event => .ran event.path event.statements.length
  | .returned _ => .returned
  | .skipped => .skipped
  | .error reason => .error reason

abbrev Audit := AuditedEvaluation.Audit Summary
abbrev Operation := Request → Output

def execute (operation : Operation) (request : Request) (history : List Audit) : Output × List Audit :=
  AuditedEvaluation.record summary request.occurrence (operation request) history

def flowModel (program : Program) (environment : Environment) : ControlFlowImplementation Request Event Path where
  calculation := {
    inScope := fun _ => True
    produced := fun request event => evaluate program request = .ran event
    correct := fun request event => ∃ guard before, request.guard = some guard ∧ request.counter = some before ∧
      event.after = reference environment guard before
    consumed := fun _ _ _ => False }
  follows := fun _ event path => event.path = path

def blockModel (program : Program) (environment : Environment) : BlockDelimitation Unit Statement where
  inScope := fun _ => True
  sourceRegion := fun _ statements => ∃ parsed, sourceParse program = .ok parsed ∧ parsed.body ++ parsed.tail = statements
  intendedBlock := fun _ statements => statements = environment.intended
  explicitlyDelimited := fun _ statements => ∃ parsed, sourceParse program = .ok parsed ∧ parsed.explicit = true ∧
    parsed.body = statements ∧ parsed.tail = []

def repairedTokens : List Token := [.ifGuard, .openBlock, .statement first, .statement second, .closeBlock]
def missingTokens : List Token := [.ifGuard, .statement first, .statement second]
def repaired : Program := .block (some repairedTokens)
def missing : Program := .block (some missingTokens)
def repairedParsed : Parsed := ⟨[first, second], [], true⟩
def missingParsed : Parsed := ⟨[first], [second], false⟩

theorem block_event {source request event parsed}
    (known : sourceParse (.block source) = .ok parsed)
    (actual : evaluate (.block source) request = .ran event) :
    ∃ guard before, request.guard = some guard ∧ request.counter = some before ∧ event = runParsed parsed guard before := by
  cases guard : request.guard with
  | none => simp [evaluate, known, runBlock, guard] at actual
  | some value =>
    cases counter : request.counter with
    | none => simp [evaluate, known, runBlock, guard, counter] at actual
    | some before =>
      have same : runParsed parsed value before = event := Evaluation.ran.inj (by simpa [evaluate, known, runBlock, guard, counter] using actual)
      exact ⟨value, before, rfl, rfl, same.symm⟩

theorem repaired_correct (request event) (actual : evaluate repaired request = .ran event) :
    (flowModel repaired approved).calculation.correct request event := by
  rcases block_event (parsed := repairedParsed) rfl actual with ⟨guard, before, knownGuard, knownBefore, rfl⟩
  refine ⟨guard, before, knownGuard, knownBefore, ?_⟩
  cases guard <;> simp [runParsed, repairedParsed, reference, approved]

theorem repaired_no_670 : ¬ AlwaysIncorrectControlFlowImplementation (flowModel repaired approved) :=
  correctImplementations_exclude_alwaysIncorrect (fun request event _ actual => repaired_correct request event actual)

theorem repaired_parse : sourceParse repaired = .ok repairedParsed := rfl
theorem missing_parse : sourceParse missing = .ok missingParsed := rfl

theorem missing_is_483 : IncorrectBlockDelimitation (blockModel missing approved) () := by
  simp [IncorrectBlockDelimitation, blockModel, missing_parse, missingParsed, approved, first, second]

theorem repaired_no_483 : ¬ IncorrectBlockDelimitation (blockModel repaired approved) () := by
  simp [IncorrectBlockDelimitation, blockModel, repaired_parse, repairedParsed, approved, first, second]

theorem misplaced_tail_changes_false_path {source environment}
    (changes : ∀ parsed, sourceParse (.block source) = .ok parsed →
      parsed.body ++ parsed.tail = environment.intended →
      ∀ before, sequence parsed.tail before ≠ reference environment false before)
    (block : IncorrectBlockDelimitation (blockModel (.block source) environment) ()) :
    AlwaysIncorrectControlFlowImplementation (flowModel (.block source) environment) := by
  obtain ⟨_, statements, ⟨parsed, known, region⟩, intended, _, _⟩ := block
  refine ⟨.notTaken, ⟨⟨0, some false, some 0⟩, runParsed parsed false 0, trivial, ?_, rfl⟩, ?_⟩
  · change evaluate (.block source) _ = .ran _
    simp [evaluate, known, runBlock]
  intro request event _ actual path
  rcases block_event known actual with ⟨guard, before, knownGuard, knownBefore, rfl⟩
  cases guard with
  | true => simp [flowModel, runParsed] at path
  | false =>
    intro correct
    rcases correct with ⟨expectedGuard, expectedBefore, expectedG, expectedB, equality⟩
    have sameG : expectedGuard = false := Option.some.inj (expectedG.symm.trans knownGuard)
    have sameB : expectedBefore = before := Option.some.inj (expectedB.symm.trans knownBefore)
    subst expectedGuard
    subst expectedBefore
    exact changes parsed known (region.trans intended) before equality

theorem missing_is_670 : AlwaysIncorrectControlFlowImplementation (flowModel missing approved) := by
  apply misplaced_tail_changes_false_path _ missing_is_483
  intro parsed known _ before
  cases missing_parse.symm.trans known
  simp [missingParsed, reference, approved, sequence, step, second]

theorem repaired_available (guard : Bool) (before : Nat) :
    evaluate repaired ⟨1, some guard, some before⟩ = .ran (runParsed repairedParsed guard before) := rfl

theorem no_execution_no_670 (program environment)
    (absent : ∀ request event, evaluate program request ≠ .ran event) :
    ¬ AlwaysIncorrectControlFlowImplementation (flowModel program environment) := by
  rintro ⟨_, ⟨request, event, _, actual, _⟩, _⟩
  exact absent request event actual

theorem reset_not_always_wrong : ¬ AlwaysIncorrectControlFlowImplementation (flowModel .reset identity) := by
  rintro ⟨path, ⟨request, event, _, actual, follows⟩, wrong⟩
  change evaluate .reset request = .ran event at actual
  cases counter : request.counter with
  | none => simp [evaluate, counter] at actual
  | some before =>
    have same : (⟨.straight, [.reset], 0⟩ : Event) = event := Evaluation.ran.inj (by simpa [evaluate, counter, step] using actual)
    cases same
    have pathStraight : path = .straight := follows.symm
    subst path
    exact wrong ⟨1, some false, some 0⟩ ⟨.straight, [.reset], 0⟩ trivial rfl rfl ⟨false, 0, rfl, rfl, rfl⟩

theorem execute_audit (operation request history) :
    (execute operation request history).2 = history ++ [⟨request.occurrence, summary (operation request)⟩] := rfl

end CWE.BlockControlProtocol
