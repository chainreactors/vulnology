import Vulnology.CWE.SecurityInformationModel
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.SecurityInformationRuntime

inductive Key where | attack | benign | internal | ordinary | unknown deriving DecidableEq
inductive Channel where | record | display | process deriving DecidableEq
inductive Origin where | external | internal deriving DecidableEq
inductive Nature where | executable | document deriving DecidableEq
inductive Cell where | origin (value : Origin) | nature (value : Nature) | padding deriving DecidableEq
structure Datum where
  origin : Origin
  nature : Nature
  relevant : Bool
  deriving DecidableEq
structure Environment where
  sources : List (Key × Datum)
inductive Edit where | preserve | head | withoutOrigin | withoutPadding | corrupt | omit | discard deriving DecidableEq
inductive Projection where | complete | head | withoutOrigin | withoutPadding | empty deriving DecidableEq
inductive Failure where
  | unknownEnvironment | unknownInput | unknownSource | ambiguousSource | missingRecord | ambiguousRecord
  | missingOrigin | ambiguousOrigin | missingNature | ambiguousNature | unknownWriter | writerFull | unsupported
  deriving DecidableEq
inductive Input where
  | capture (key : Key) (channel : Channel)
  | decide (key : Key) (channel : Channel)
  | analyze (key : Key) (channel : Channel)
  | unsupported
  deriving DecidableEq
structure Request where
  occurrence : Nat
  input : Option Input
  deriving DecidableEq
structure Capture where
  occurrence : Nat
  key : Key
  channel : Channel
  deriving DecidableEq
structure Entry where
  occurrence : Nat
  key : Key
  cells : List Cell
  deriving DecidableEq
inductive UseKind where | decision | analysis deriving DecidableEq
inductive Outcome where
  | decision (allowed : Bool)
  | analysis (origin : Origin) (nature : Nature)
  | failed (reason : Failure)
  deriving DecidableEq
structure Use where
  key : Key
  channel : Channel
  kind : UseKind
  outcome : Outcome
  observed : List (Channel × Entry)
  before : List Capture
  deriving DecidableEq
inductive Trace where
  | captured (capture : Capture)
  | written (occurrence : Nat) (cell : Cell)
  | used (use : Use)
  | error (reason : Failure)
  deriving DecidableEq
structure Machine where
  captures : List Capture
  outputs : List (Channel × Entry)
  uses : List Use
  remainingCells : Option Nat
  pending : List Cell
  failure : Option Failure
  trace : List Trace
  reportedCells : Nat
  deriving DecidableEq

def initial (credits : Option Nat) : Machine := ⟨[],[],[],credits,[],none,[],0⟩
def payload (datum : Datum) : List Cell := [.origin datum.origin,.nature datum.nature,.padding]
def project : Projection → List Cell → List Cell
  | .complete,cells => cells
  | .head,cells => cells.take 1
  | .withoutOrigin,cells => cells.filter (fun cell => match cell with | .origin _ => false | .nature _ | .padding => true)
  | .withoutPadding,cells => cells.filter (fun cell => match cell with | .padding => false | .origin _ | .nature _ => true)
  | .empty,_ => []
def transform : Edit → List Cell → List Cell
  | .preserve,cells => project .complete cells
  | .head,cells => project .head cells
  | .withoutOrigin,cells => project .withoutOrigin cells
  | .withoutPadding,cells => project .withoutPadding cells
  | .omit,cells | .discard,cells => project .empty cells
  | .corrupt,cells => cells.map (fun cell => match cell with
    | .nature .executable => .nature .document
    | .nature .document => .nature .executable
    | .origin value => .origin value
    | .padding => .padding)
def original (environment : Environment) (key : Key) : Except Failure Datum :=
  CheckedInput.lookupUnique .unknownSource .ambiguousSource key environment.sources
def entriesIn (channel : Channel) (outputs : List (Channel × Entry)) : List Entry :=
  outputs.filterMap (fun output => if output.1 == channel then some output.2 else none)
def entries (channel : Channel) (state : Machine) : List Entry := entriesIn channel state.outputs
def forCapture (capture : Capture) (state : Machine) : List Entry :=
  (entries capture.channel state).filter (fun entry => entry.occurrence == capture.occurrence)
def readStored (key : Key) (channel : Channel) (outputs : List (Channel × Entry)) : Except Failure Entry :=
  CheckedInput.lookupUnique .missingRecord .ambiguousRecord key ((entriesIn channel outputs).map (fun entry => (entry.key,entry)))
def readEntry (key : Key) (channel : Channel) (state : Machine) : Except Failure Entry := readStored key channel state.outputs
def readNature (cells : List Cell) : Except Failure Nature :=
  CheckedInput.lookupUnique .missingNature .ambiguousNature () (cells.filterMap (fun cell =>
    match cell with | .nature value => some ((),value) | .origin _ | .padding => none))
def readOrigin (cells : List Cell) : Except Failure Origin :=
  CheckedInput.lookupUnique .missingOrigin .ambiguousOrigin () (cells.filterMap (fun cell =>
    match cell with | .origin value => some ((),value) | .nature _ | .padding => none))
def interpret (kind : UseKind) (cells : List Cell) : Except Failure Outcome := do
  match kind with
  | .decision => let nature ← readNature cells; pure (.decision (nature == .document))
  | .analysis => let origin ← readOrigin cells; let nature ← readNature cells; pure (.analysis origin nature)
def reference (datum : Datum) : UseKind → Outcome
  | .decision => .decision (datum.nature == .document)
  | .analysis => .analysis datum.origin datum.nature

def readFrom (key : Key) (channel : Channel) (kind : UseKind) (outputs : List (Channel × Entry)) : Except Failure Outcome := do
  let entry ← readStored key channel outputs
  interpret kind entry.cells
def observedOutcome : Except Failure Outcome → Outcome
  | .ok value => value
  | .error reason => .failed reason

/-- Fix only the selected actual occurrence. Duplicate keys/other errors remain;
if its record is absent, insert only that one original occurrence. -/
def repair (actual : Capture) (datum : Datum) (outputs : List (Channel × Entry)) : List (Channel × Entry) :=
  let selected := fun output : Channel × Entry => output.1 == .record && output.2.occurrence == actual.occurrence
  let corrected : Channel × Entry := (.record,⟨actual.occurrence,actual.key,payload datum⟩)
  if outputs.any selected then outputs.map (fun output => if selected output then corrected else output)
  else outputs ++ [corrected]

def reject (state : Machine) (reason : Failure) : Machine :=
  { state with failure := some reason, trace := state.trace ++ [.error reason] }
def writeCells (capture : Capture) : List Cell → Machine → Machine
  | pending,state => match state.failure with
    | some _ => state
    | none => match pending with
      | [] => { state with pending := [] }
      | cell :: rest => match state.remainingCells with
        | none => reject state .unknownWriter
        | some 0 => reject state .writerFull
        | some (credits+1) => writeCells capture rest { state with
            outputs := state.outputs.map (fun output =>
              if output.2.occurrence == capture.occurrence then
                (output.1,{ output.2 with cells := output.2.cells ++ [cell] }) else output)
            remainingCells := some credits
            pending := rest
            trace := state.trace ++ [.written capture.occurrence cell]
            reportedCells := state.reportedCells+1 }
def capture (edit : Edit) (key : Key) (channel : Channel) (datum : Datum) (state : Machine) : Machine :=
  let actual : Capture := ⟨state.captures.length,key,channel⟩
  let pending := transform edit (payload datum)
  let active := { state with
    captures := state.captures ++ [actual]
    trace := state.trace ++ [.captured actual] }
  match edit with
  | .discard => active
  | .preserve | .head | .withoutOrigin | .withoutPadding | .corrupt | .omit =>
      writeCells actual pending { active with
        outputs := active.outputs ++ [(channel,⟨actual.occurrence,key,[]⟩)]
        pending := pending }
def consume (key : Key) (channel : Channel) (kind : UseKind) (state : Machine) : Machine :=
  let result := readFrom key channel kind state.outputs
  let use : Use := ⟨key,channel,kind,observedOutcome result,state.outputs,state.captures⟩
  let used := { state with uses := state.uses ++ [use], trace := state.trace ++ [.used use] }
  match result with | .ok _ => used | .error reason => reject used reason

/-- Validation is pure before capture/use admission. A capture is actual only
when appended, and a use is actual when its output/error is appended. -/
def evaluate (edit : Edit) (available : Option Environment) (request : Request) (state : Machine) : Machine :=
  match state.failure with
  | some _ => state
  | none => match (show Except Failure Machine from do
      let environment ← CheckedInput.require .unknownEnvironment available
      let input ← CheckedInput.require .unknownInput request.input
      match input with
      | .unsupported => .error .unsupported
      | .capture key channel => let datum ← original environment key; pure (capture edit key channel datum state)
      | .decide key channel => let _ ← original environment key; pure (consume key channel .decision state)
      | .analyze key channel => let _ ← original environment key; pure (consume key channel .analysis state)) with
    | .ok result => result
    | .error reason => reject state reason
abbrev Operation := Option Environment → Request → Machine → Machine
def run (operation : Operation) (available : Option Environment) : List Request → Machine → Machine
  | [],state => state
  | request :: rest,state => run operation available rest (operation available request state)
structure Summary where
  captures : Nat
  outputs : Nat
  uses : Nat
  pending : Nat
  failure : Option Failure
  deriving DecidableEq
def summary (state : Machine) : Summary := ⟨state.captures.length,state.outputs.length,state.uses.length,state.pending.length,state.failure⟩
abbrev Audit := AuditedEvaluation.Audit Summary
def execute (operation : Operation) (available : Option Environment) (request : Request) (state : Machine) (history : List Audit) : Machine × List Audit :=
  match state.failure with
  | some _ => (state,history)
  | none => AuditedEvaluation.record summary request.occurrence (operation available request state) history

def relevant (environment : Environment) (actual : Capture) : Prop := ∃ datum, original environment actual.key = .ok datum ∧ datum.relevant = true
/-- Recording is interpreted at the SAME actual consumer snapshot, so a later
bad record cannot be paired with an earlier unrelated outcome. -/
abbrev informationModel (environment : Environment) : SecurityRecordingInformation Unit (Capture × Use) where
  inScope := fun _ => True
  important := fun _ information => information.1 ∈ information.2.before ∧ relevant environment information.1
  requiredDelivery := fun _ information mode => information.1 ∈ information.2.before ∧ information.1.channel = .record ∧ mode = .record
  recorded := fun _ information => ∃ entry ∈ entriesIn .record information.2.observed, entry.occurrence = information.1.occurrence
  displayed := fun _ information => ∃ entry ∈ entriesIn .display information.2.observed, entry.occurrence = information.1.occurrence
abbrev lossModel (environment : Environment) (state : Machine) : SecurityInformationLoss Unit (Capture × Use) Use where
  recording := informationModel environment
  improperlyRecorded := fun _ information => ∃ datum entry, original environment information.1.key = .ok datum ∧
    entry ∈ entriesIn .record information.2.observed ∧ entry.occurrence = information.1.occurrence ∧ entry.cells ≠ payload datum
  used := fun _ information use => use = information.2 ∧ use ∈ state.uses ∧ information.1 ∈ use.before ∧
    information.1.key = use.key ∧ information.1.channel = .record ∧ use.channel = .record ∧
    use.outcome = observedOutcome (readFrom use.key use.channel use.kind use.observed)
  recordingCausedIncorrectDecision := fun _ information use => ∃ datum allowed,
    original environment information.1.key = .ok datum ∧ use.kind = .decision ∧ use.outcome = .decision allowed ∧
    .decision allowed ≠ reference datum .decision ∧
    readFrom use.key use.channel use.kind (repair information.1 datum use.observed) = .ok (reference datum use.kind)
  recordingHamperedLaterAnalysis := fun _ information use => ∃ datum,
    original environment information.1.key = .ok datum ∧ use.kind = .analysis ∧ use.outcome ≠ reference datum .analysis ∧
    readFrom use.key use.channel use.kind (repair information.1 datum use.observed) = .ok (reference datum use.kind)

def StrictReduction (output input : List Cell) : Prop := output.Sublist input ∧ output.length < input.length
def actualReduction (environment : Environment) (transformation : Capture × Entry) : Prop :=
  ∃ datum, original environment transformation.1.key = .ok datum ∧ StrictReduction transformation.2.cells (payload datum)
/-- Both original source/nature meanings must differ BEFORE the SAME projection
creates equality. Existing aliases/equal meanings cannot establish new obscurity. -/
def obscures (environment : Environment) (transformation : Capture × Entry) : Prop :=
  ∃ datum otherKey other projection,
    original environment transformation.1.key = .ok datum ∧ original environment otherKey = .ok other ∧
    (datum.origin ≠ other.origin ∨ datum.nature ≠ other.nature) ∧
    payload datum ≠ payload other ∧
    project projection (payload datum) = transformation.2.cells ∧ project projection (payload other) = transformation.2.cells
abbrev truncationModel (environment : Environment) (state : Machine) : SecurityInformationTruncation Unit Capture (Capture × Entry) where
  inScope := fun _ => True
  relevant := fun _ actual => relevant environment actual
  performed := fun _ transformation => transformation.1 ∈ state.captures ∧
    transformation.2 ∈ entries transformation.1.channel state ∧ transformation.2.occurrence = transformation.1.occurrence
  input := fun transformation actual => transformation.1 = actual
  displayTruncated := fun _ transformation => transformation.1.channel = .display ∧ actualReduction environment transformation
  recordingTruncated := fun _ transformation => transformation.1.channel = .record ∧ actualReduction environment transformation
  processingTruncated := fun _ transformation => transformation.1.channel = .process ∧ actualReduction environment transformation
  canObscureSourceOrNature := fun _ transformation _ => obscures environment transformation

theorem evaluate_failed (edit available request state reason) (failed : state.failure = some reason) : evaluate edit available request state = state := by simp only [evaluate,failed]
theorem execute_failed (operation available request state history reason) (failed : state.failure = some reason) : execute operation available request state history = (state,history) := by simp only [execute,failed]
theorem execute_fresh (operation available request state history) (fresh : state.failure = none) :
    execute operation available request state history = (operation available request state,history ++ [⟨request.occurrence,summary (operation available request state)⟩]) := by
  simp only [execute,fresh,AuditedEvaluation.record]

end CWE.SecurityInformationRuntime
