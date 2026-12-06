import Vulnology.CWE.SwitchControl
import Vulnology.CWE.BlockControlProtocol

/-! Closed switch source language. Case bodies reuse the existing actual
statement interpreter and transition certificates. Case/default labels and
break/return delimiters are parsed from source, never inferred from reports. -/
namespace CWE.SwitchControlProtocol

open BlockControlProtocol (Statement step sequence Step sequence_runs)

inductive Label where
  | caseOf (value : Nat) | defaultCase
  deriving DecidableEq

inductive Stop where
  | fallthrough | breakSwitch | returnSwitch
  deriving DecidableEq

structure Branch where
  label : Label
  body : List Statement
  stop : Stop
  deriving DecidableEq

inductive Token where
  | label (value : Label) | statement (value : Statement)
  | breakSwitch | returnSwitch | unknown
  deriving DecidableEq

inductive Failure where
  | missingSource | missingLabel | unexpectedToken | duplicateLabel
  | missingSelector | missingState | unapprovedInput | notSwitch | denied
  deriving DecidableEq

def parseBody : List Token → Except Failure (List Statement × Stop × List Token)
  | [] => .ok ([], .fallthrough, [])
  | .label label :: rest => .ok ([], .fallthrough, .label label :: rest)
  | .breakSwitch :: rest => .ok ([], .breakSwitch, rest)
  | .returnSwitch :: rest => .ok ([], .returnSwitch, rest)
  | .statement statement :: rest => do
    let (body, stop, tail) ← parseBody rest
    pure (statement :: body, stop, tail)
  | .unknown :: _ => .error .unexpectedToken

def parseWithFuel : Nat → List Token → List Label → Except Failure (List Branch)
  | 0, _, _ => .error .unexpectedToken
  | _ + 1, [], _ => .ok []
  | fuel + 1, .label label :: rest, seen =>
    if label ∈ seen then .error .duplicateLabel else do
      let (body, stop, tail) ← parseBody rest
      pure (⟨label, body, stop⟩ :: (← parseWithFuel fuel tail (label :: seen)))
  | _ + 1, _, _ => .error .missingLabel

def parse (tokens : List Token) : Except Failure (List Branch) :=
  parseWithFuel (tokens.length + 1) tokens []

def caseLabels (branches : List Branch) : List Nat :=
  branches.filterMap (fun branch => match branch.label with | .caseOf value => some value | .defaultCase => none)

def hasDefault (branches : List Branch) : Bool :=
  branches.any (fun branch => branch.label == .defaultCase)

def suffixAt (label : Label) : List Branch → List Branch
  | [] => []
  | branch :: rest => if branch.label = label then branch :: rest else suffixAt label rest

def select (branches : List Branch) (selector : Nat) : List Branch :=
  let matched := suffixAt (.caseOf selector) branches
  if matched.isEmpty then suffixAt .defaultCase branches else matched

def visits : List Branch → List Branch
  | [] => []
  | branch :: rest => branch :: (if branch.stop = .fallthrough then visits rest else [])

def statements (trace : List Branch) : List Statement := trace.flatMap Branch.body
def codeTrace (trace : List Branch) : List Branch := trace.filter (fun branch => !branch.body.isEmpty)

structure Event where
  visited : List Branch
  executed : List Statement
  after : Nat
  deriving DecidableEq

def run (branches : List Branch) (selector before : Nat) : Event :=
  let trace := visits (select branches selector)
  let actual := statements trace
  ⟨trace, actual, sequence actual before⟩

theorem run_has_actual_steps (branches selector before) :
    TransitionSystem.Runs Step before (run branches selector before).executed
      (run branches selector before).after := sequence_runs _ _

inductive Domain where
  | all | zero | empty
  deriving DecidableEq

def admitted : Domain → Nat → Bool
  | .all, _ => true
  | .zero, selector => selector == 0
  | .empty, _ => false

structure Environment where
  domain : Domain
  singleBranch : Bool
  deriving DecidableEq

def approved : Environment := ⟨.all, true⟩
def intentional : Environment := ⟨.all, false⟩
def restricted : Environment := ⟨.zero, true⟩

structure Request where
  occurrence : Nat
  selector : Option Nat
  counter : Option Nat
  deriving DecidableEq

inductive Program where
  | switch (source : Option (List Token)) | deadSwitch (source : Option (List Token))
  | constant (value : Nat) | reject
  deriving DecidableEq

def sourceParse : Program → Except Failure (List Branch)
  | .switch none | .deadSwitch none => .error .missingSource
  | .switch (some tokens) | .deadSwitch (some tokens) => parse tokens
  | _ => .error .notSwitch

inductive Evaluation where
  | ran (event : Event) | returned (value : Nat) | skipped | error (reason : Failure)
  deriving DecidableEq

def runRequest (branches : List Branch) (environment : Environment) (request : Request) : Evaluation :=
  match request.selector with
  | none => .error .missingSelector
  | some selector => if !admitted environment.domain selector then .error .unapprovedInput else
    match request.counter with
    | none => .error .missingState
    | some before => .ran (run branches selector before)

def evaluate (environment : Environment) (program : Program) (request : Request) : Evaluation :=
  match program with
  | .constant value => .returned value
  | .reject => .error .denied
  | .switch _ => match sourceParse program with
    | .error reason => .error reason
    | .ok branches => runRequest branches environment request
  | .deadSwitch _ => match sourceParse program with
    | .error reason => .error reason
    | .ok _ => .skipped

inductive Reporting where
  | exact | erase | forge (count : Nat)
  deriving DecidableEq

structure Output where
  result : Evaluation
  reportedBranches : Option Nat
  deriving DecidableEq

def actualCount : Evaluation → Option Nat
  | .ran event => some (codeTrace event.visited).length
  | _ => none

def present (reporting : Reporting) (evaluation : Evaluation) : Output :=
  ⟨evaluation, match reporting with | .exact => actualCount evaluation | .erase => none | .forge count => some count⟩

inductive Summary where
  | ran (branchCount statementCount : Nat) | returned | skipped | error (reason : Failure)
  deriving DecidableEq

def summary (output : Output) : Summary :=
  match output.result with
  | .ran event => .ran (codeTrace event.visited).length event.executed.length
  | .returned _ => .returned
  | .skipped => .skipped
  | .error reason => .error reason

abbrev Audit := AuditedEvaluation.Audit Summary
abbrev Operation := Request → Output

def execute (operation : Operation) (request : Request) (history : List Audit) : Output × List Audit :=
  AuditedEvaluation.record summary request.occurrence (operation request) history

def staticModel (program : Program) : MultipleConditionExpression Unit Nat where
  inScope := fun _ => True
  conditions := fun _ labels => ∃ branches, sourceParse program = .ok branches ∧ caseLabels branches = labels
  hasDefault := fun _ => ∃ branches, sourceParse program = .ok branches ∧ hasDefault branches = true

def reference (environment : Environment) (branches : List Branch) (selector before : Nat) : Nat :=
  if environment.singleBranch then
    sequence (statements ((codeTrace (visits (select branches selector))).take 1)) before
  else (run branches selector before).after

def flowModel (environment : Environment) (program : Program) :
    ControlFlowImplementation Request Event (List Label) where
  calculation := {
    inScope := fun request => ∃ selector, request.selector = some selector ∧ admitted environment.domain selector = true
    produced := fun request event => evaluate environment program request = .ran event
    correct := fun request event => ∃ branches selector before,
      sourceParse program = .ok branches ∧ request.selector = some selector ∧ request.counter = some before ∧
      event.after = reference environment branches selector before
    consumed := fun _ _ _ => False }
  follows := fun _ event path => event.visited.map Branch.label = path

def switchModel (environment : Environment) (program : Program) : SwitchExecution Unit Request Branch where
  inScope := fun _ => True
  approvedInput := fun _ request => ∃ selector, request.selector = some selector ∧ admitted environment.domain selector = true
  executed := fun _ request trace => ∃ event, (flowModel environment program).calculation.produced request event ∧ codeTrace event.visited = trace
  containsCode := fun branch => branch.body ≠ []
  omittedBreak := fun branch => branch.stop = .fallthrough
  intendedStop := fun _ _ => environment.singleBranch = true

def first : Statement := .increment 10
def second : Statement := .increment 11
def a : Branch := ⟨.caseOf 0, [first], .breakSwitch⟩
def b : Branch := ⟨.caseOf 1, [second], .breakSwitch⟩
def fallbackBranch : Branch := ⟨.defaultCase, [.noop], .breakSwitch⟩
def safeTokens : List Token := [.label (.caseOf 0), .statement first, .breakSwitch,
  .label (.caseOf 1), .statement second, .breakSwitch, .label .defaultCase, .statement .noop, .breakSwitch]
def missingDefaultTokens : List Token := [.label (.caseOf 0), .statement first, .breakSwitch,
  .label (.caseOf 1), .statement second, .breakSwitch]
def missingBreakTokens : List Token := [.label (.caseOf 0), .statement first,
  .label (.caseOf 1), .statement second, .breakSwitch, .label .defaultCase, .statement .noop, .breakSwitch]
def repaired : Program := .switch (some safeTokens)
def missingDefault : Program := .switch (some missingDefaultTokens)
def missingBreak : Program := .switch (some missingBreakTokens)
def safeBranches : List Branch := [a,b,fallbackBranch]
def faultyBranches : List Branch := [{ a with stop := .fallthrough },b,fallbackBranch]
def sample : Request := ⟨41,some 0,some 0⟩

theorem repaired_parse : sourceParse repaired = .ok safeBranches := rfl
theorem missing_default_parse : sourceParse missingDefault = .ok [a,b] := rfl
theorem missing_break_parse : sourceParse missingBreak = .ok faultyBranches := rfl

theorem repaired_no_478 : ¬ MissingDefaultCase (staticModel repaired) () := by
  simp [MissingDefaultCase, staticModel, repaired_parse, safeBranches, hasDefault, fallbackBranch, a, b]

theorem missing_default_is_478 : MissingDefaultCase (staticModel missingDefault) () := by
  simp [MissingDefaultCase, staticModel, missing_default_parse, caseLabels, hasDefault, a, b]

theorem missing_break_is_484 : OmittedBreakInSwitch (switchModel approved missingBreak) () := by
  refine ⟨trivial, sample, [], { a with stop := .fallthrough }, b, [], ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · exact ⟨0,rfl,rfl⟩
  · exact ⟨run faultyBranches 0 0,rfl,rfl⟩
  · decide
  · simp [switchModel,a]
  · simp [switchModel,b]

theorem intentional_no_484 (program) : ¬ OmittedBreakInSwitch (switchModel intentional program) () := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, impossible⟩
  cases impossible

theorem absent_execution_no_484 (environment program)
    (absent : ∀ request event, evaluate environment program request ≠ .ran event) :
    ¬ OmittedBreakInSwitch (switchModel environment program) () := by
  rintro ⟨_, request, _, _, _, _, _, ⟨event, actual, _⟩, _⟩
  exact absent request event actual

theorem at_most_one_code_branch_no_484 (environment program)
    (single : ∀ request event, evaluate environment program request = .ran event →
      (codeTrace event.visited).length ≤ 1) :
    ¬ OmittedBreakInSwitch (switchModel environment program) () := by
  rintro ⟨_, request, earlier, first, next, suffix, _, ⟨event, actual, trace⟩, _⟩
  have bound := single request event actual
  rw [trace] at bound
  simp at bound
  omega

theorem switch_event {source branches environment request event}
    (parsed : sourceParse (.switch source) = .ok branches)
    (actual : evaluate environment (.switch source) request = .ran event) :
    ∃ selector before, request.selector = some selector ∧ request.counter = some before ∧
      admitted environment.domain selector = true ∧ event = run branches selector before := by
  cases selected : request.selector with
  | none => simp [evaluate,parsed,runRequest,selected] at actual
  | some selector =>
    cases allowed : admitted environment.domain selector with
    | false => simp [evaluate,parsed,runRequest,selected,allowed] at actual
    | true =>
      cases state : request.counter with
      | none => simp [evaluate,parsed,runRequest,selected,allowed,state] at actual
      | some before =>
        have same : run branches selector before = event := Evaluation.ran.inj
          (by simpa [evaluate,parsed,runRequest,selected,allowed,state] using actual)
        exact ⟨selector,before,rfl,rfl,allowed,same.symm⟩

theorem fallthrough_changes_path_result {source branches environment}
    (parsed : sourceParse (.switch source) = .ok branches)
    (changes : ∀ visited earlier first next suffix,
      codeTrace visited = earlier ++ first :: next :: suffix →
      first ≠ next → first.body ≠ [] → next.body ≠ [] → first.stop = .fallthrough →
      environment.singleBranch = true → ∀ selector before, admitted environment.domain selector = true →
      (run branches selector before).visited.map Branch.label = visited.map Branch.label →
      (run branches selector before).after ≠ reference environment branches selector before)
    (fallthrough : OmittedBreakInSwitch (switchModel environment (.switch source)) ()) :
    AlwaysIncorrectControlFlowImplementation (flowModel environment (.switch source)) := by
  obtain ⟨_, input, earlier, first, next, suffix, allowed, ⟨event, actual, trace⟩,
    distinct, firstCode, nextCode, omitted, intended⟩ := fallthrough
  refine ⟨event.visited.map Branch.label, ⟨input, event, allowed, actual, rfl⟩, ?_⟩
  intro request other _ produced samePath correct
  obtain ⟨selector, before, selected, initial, admittedHere, rfl⟩ := switch_event parsed produced
  obtain ⟨observed, sel, state, known, selection, counter, equal⟩ := correct
  cases parsed.symm.trans known
  cases selected.symm.trans selection
  cases initial.symm.trans counter
  exact changes event.visited earlier first next suffix trace distinct firstCode nextCode omitted intended
    selector before admittedHere samePath equal

theorem statements_codeTrace (trace : List Branch) : statements (codeTrace trace) = statements trace := by
  induction trace with
  | nil => rfl
  | cons branch rest ih =>
    by_cases empty : branch.body = []
    · simp [codeTrace,statements,empty] at ih ⊢
      exact ih
    · simpa [codeTrace,statements,empty] using congrArg (branch.body ++ ·) ih

theorem single_code_branch_reference {environment branches selector before}
    (single : (codeTrace (visits (select branches selector))).length ≤ 1) :
    (run branches selector before).after = reference environment branches selector before := by
  have whole : (codeTrace (visits (select branches selector))).take 1 =
      codeTrace (visits (select branches selector)) := List.take_of_length_le single
  simp [reference,whole,statements_codeTrace,run]

theorem at_most_one_code_branch_no_670 {source branches environment}
    (parsed : sourceParse (.switch source) = .ok branches)
    (single : ∀ request event, evaluate environment (.switch source) request = .ran event →
      (codeTrace event.visited).length ≤ 1) :
    ¬ AlwaysIncorrectControlFlowImplementation (flowModel environment (.switch source)) := by
  apply correctImplementations_exclude_alwaysIncorrect
  intro request event _ actual
  have count := single request event actual
  rcases switch_event parsed actual with ⟨selector,before,selected,state,_,rfl⟩
  exact ⟨branches,selector,before,parsed,selected,state,single_code_branch_reference count⟩

theorem suffix_members {label branches branch}
    (member : branch ∈ suffixAt label branches) : branch ∈ branches := by
  induction branches with
  | nil => exact member
  | cons head rest ih =>
    by_cases same : head.label = label
    · simpa [suffixAt,same] using member
    · exact List.mem_cons_of_mem head (ih (by simpa [suffixAt,same] using member))

theorem select_members {branches selector branch}
    (member : branch ∈ select branches selector) : branch ∈ branches := by
  unfold select at member
  dsimp only at member
  split at member <;> exact suffix_members member

theorem stopping_visits_single {branches : List Branch}
    (stops : ∀ branch ∈ branches, branch.stop ≠ .fallthrough) :
    (codeTrace (visits branches)).length ≤ 1 := by
  cases branches with
  | nil => decide
  | cons branch rest =>
    have stop := stops branch (by simp)
    simp only [visits,stop,ite_false,codeTrace,List.filter_cons,List.filter_nil]
    split <;> simp

theorem stopped_switch_no_484 {source branches environment}
    (parsed : sourceParse (.switch source) = .ok branches)
    (stops : ∀ branch ∈ branches, branch.stop ≠ .fallthrough) :
    ¬ OmittedBreakInSwitch (switchModel environment (.switch source)) () := by
  apply at_most_one_code_branch_no_484
  intro request event actual
  rcases switch_event parsed actual with ⟨selector,before,_,_,_,rfl⟩
  exact stopping_visits_single (fun branch member => stops branch (select_members member))

theorem repaired_no_484 : ¬ OmittedBreakInSwitch (switchModel approved repaired) () := by
  apply stopped_switch_no_484 repaired_parse
  intro branch member
  simp only [safeBranches,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> decide

theorem execute_audit (operation request history) :
    (execute operation request history).2 = history ++ [⟨request.occurrence,summary (operation request)⟩] := rfl

end CWE.SwitchControlProtocol
