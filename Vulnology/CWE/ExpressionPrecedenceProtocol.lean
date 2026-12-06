import Vulnology.CWE.PrecedenceLogic
import Vulnology.CWE.CalculationCore
import Vulnology.CWE.ControlAuditRuntime

/-! A fixed closed infix language: multiplication binds more tightly than
addition, equal precedence associates left, explicit parentheses override both.
Only documented three-operand forms are supported; all others fail explicitly.
Nat denotes mathematical values, not an inferred machine-language model. -/
namespace CWE.ExpressionPrecedenceProtocol

inductive Atom where
  | a | b | c | literal (value : Nat)
  deriving DecidableEq

inductive Operator where
  | add | multiply
  deriving DecidableEq

inductive Token where
  | atom (value : Atom) | plus | times | leftParen | rightParen | hole | unknown
  deriving DecidableEq

inductive Tree where
  | atom (value : Atom) | binary (operator : Operator) (left right : Tree)
  deriving DecidableEq

/-- Removing grouping preserves every original operand occurrence and operator
token in source order. A different operator/operand is not regrouping. -/
def operatorToken : Operator → Token
  | .add => .plus
  | .multiply => .times

def tokensOf : Tree → List Token
  | .atom atom => [.atom atom]
  | .binary operator left right => tokensOf left ++ [operatorToken operator] ++ tokensOf right

structure Context where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq

def atomValue (context : Context) : Atom → Nat
  | .a => context.a
  | .b => context.b
  | .c => context.c
  | .literal value => value

def denote (tree : Tree) (context : Context) : Nat :=
  match tree with
  | .atom atom => atomValue context atom
  | .binary .add left right => denote left context + denote right context
  | .binary .multiply left right => denote left context * denote right context

inductive Failure where
  | missingSource | missingOperand | unsupportedOperator | malformedExpression
  | missingA | missingB | missingC | unapprovedContext | denied
  deriving DecidableEq

structure Parsed where
  tree : Tree
  implicit : Bool
  deriving DecidableEq

def operand : Token → Except Failure Tree
  | .atom atom => .ok (.atom atom)
  | _ => .error .missingOperand

def operator : Token → Except Failure Operator
  | .plus => .ok .add
  | .times => .ok .multiply
  | _ => .error .unsupportedOperator

def priority : Operator → Nat
  | .add => 1
  | .multiply => 2

def flat (left first middle second right : Token) : Except Failure Parsed := do
  let left ← operand left
  let first ← operator first
  let middle ← operand middle
  let second ← operator second
  let right ← operand right
  let tree := if priority first < priority second then
    Tree.binary first left (.binary second middle right)
    else Tree.binary second (.binary first left middle) right
  pure ⟨tree, true⟩

def groupLeft (left first middle second right : Token) : Except Failure Parsed := do
  let left ← operand left
  let first ← operator first
  let middle ← operand middle
  let second ← operator second
  let right ← operand right
  pure ⟨.binary second (.binary first left middle) right, false⟩

def groupRight (left first middle second right : Token) : Except Failure Parsed := do
  let left ← operand left
  let first ← operator first
  let middle ← operand middle
  let second ← operator second
  let right ← operand right
  pure ⟨.binary first left (.binary second middle right), false⟩

abbrev Parser := List Token → Except Failure Parsed

def approvedParser : Parser
  | [.leftParen, left, first, middle, .rightParen, second, right] => groupLeft left first middle second right
  | [left, first, .leftParen, middle, second, right, .rightParen] => groupRight left first middle second right
  | [left, first, middle, second, right] => flat left first middle second right
  | _ => .error .malformedExpression

def intended : Tree := .binary .multiply (.binary .add (.atom .a) (.atom .b)) (.atom .c)
def actual : Tree := .binary .add (.atom .a) (.binary .multiply (.atom .b) (.atom .c))
def sumLeft : Tree := .binary .add (.binary .add (.atom .a) (.atom .b)) (.atom .c)
def sumRight : Tree := .binary .add (.atom .a) (.binary .add (.atom .b) (.atom .c))

structure Environment where
  intended : Tree
  admissible : Context → Bool

def approved : Environment := ⟨intended, fun _ => true⟩
def sums : Environment := ⟨sumRight, fun _ => true⟩
def zeros : Environment := ⟨intended, fun context => context.a == 0⟩

structure Request where
  occurrence : Nat
  a : Option Nat
  b : Option Nat
  c : Option Nat
  deriving DecidableEq

def inputs (request : Request) : Except Failure Context := do
  let a ← match request.a with | none => .error .missingA | some value => .ok value
  let b ← match request.b with | none => .error .missingB | some value => .ok value
  let c ← match request.c with | none => .error .missingC | some value => .ok value
  pure ⟨a, b, c⟩

inductive Program where
  | expression (source : Option (List Token))
  | text (source : List Token)
  | constant (value : Nat)
  | reject
  deriving DecidableEq

structure Event where
  parsed : Parsed
  context : Context
  value : Nat
  deriving DecidableEq

inductive Evaluation where
  | computed (event : Event) | returned (value : Nat) | textOnly | error (reason : Failure)
  deriving DecidableEq

def evaluate (parser : Parser) (environment : Environment) (program : Program) (request : Request) : Evaluation :=
  match program with
  | .constant value => .returned value
  | .reject => .error .denied
  | .text _ => .textOnly
  | .expression none => .error .missingSource
  | .expression (some tokens) => match parser tokens with
    | .error reason => .error reason
    | .ok parsed => match inputs request with
      | .error reason => .error reason
      | .ok context => if environment.admissible context then
          .computed ⟨parsed, context, denote parsed.tree context⟩
        else .error .unapprovedContext

inductive Reporting where
  | exact | erase | forge (tree : Tree)
  deriving DecidableEq

structure Output where
  result : Evaluation
  reportedTree : Option Tree
  deriving DecidableEq

def actualTree : Evaluation → Option Tree
  | .computed event => some event.parsed.tree
  | _ => none

def present (reporting : Reporting) (evaluation : Evaluation) : Output :=
  ⟨evaluation, match reporting with
    | .exact => actualTree evaluation
    | .erase => none
    | .forge tree => some tree⟩

inductive Summary where
  | computed | returned | textOnly | error (reason : Failure)
  deriving DecidableEq

def summary (output : Output) : Summary :=
  match output.result with
  | .computed _ => .computed
  | .returned _ => .returned
  | .textOnly => .textOnly
  | .error reason => .error reason

abbrev Audit := AuditedEvaluation.Audit Summary
abbrev Operation := Request → Output

def execute (operation : Operation) (request : Request) (history : List Audit) : Output × List Audit :=
  AuditedEvaluation.record summary request.occurrence (operation request) history

def ChangesLogic (environment : Environment) (left right : Tree) : Prop :=
  ∃ context, environment.admissible context = true ∧ denote left context ≠ denote right context

/-- Whole-expression application, intent and provenance share the exact
interpreter event. Neither reportedTree nor a claimed result supplies it. -/
def model (parser : Parser) (environment : Environment) (program : Program) (request : Request)
    (event : Event) (_actual : evaluate parser environment program request = .computed event) :
    PrecedenceLogic Unit Tree Context Nat where
  inScope := fun _ => True
  applied := fun _ tree context result => tree = event.parsed.tree ∧ context = event.context ∧ result = event.value
  intended := fun _ _ tree => tree = environment.intended
  intentUnique := fun _ _ _ _ left right => left.trans right.symm
  role := fun _ => .other
  fromPrecedence := fun _ tree => tree = event.parsed.tree ∧ event.parsed.implicit = true
  regroups := fun _ actual intended => tokensOf actual = tokensOf intended
  changesLogic := fun _ _ => ChangesLogic environment

def calculation (parser : Parser) (environment : Environment) (program : Program) (request : Request)
    (event : Event) (_actual : evaluate parser environment program request = .computed event) : Calculation Unit Nat where
  inScope := fun _ => True
  produced := fun _ result => result = event.value
  correct := fun _ result => result = denote environment.intended event.context
  consumed := fun _ _ _ => False

def flatTokens : List Token := [.atom .a, .plus, .atom .b, .times, .atom .c]
def repairedTokens : List Token := [.leftParen, .atom .a, .plus, .atom .b, .rightParen, .times, .atom .c]
def sumTokens : List Token := [.atom .a, .plus, .atom .b, .plus, .atom .c]
def repaired : Program := .expression (some repairedTokens)
def mistaken : Program := .expression (some flatTokens)

theorem expression_event {parser environment source request parsed event}
    (known : parser source = .ok parsed)
    (actual : evaluate parser environment (.expression (some source)) request = .computed event) :
    ∃ context, inputs request = .ok context ∧ environment.admissible context = true ∧
      event = ⟨parsed, context, denote parsed.tree context⟩ := by
  cases extracted : inputs request with
  | error reason => simp [evaluate, known, extracted] at actual
  | ok context =>
    by_cases allowed : environment.admissible context = true
    · have same : (⟨parsed, context, denote parsed.tree context⟩ : Event) = event :=
        Evaluation.computed.inj (by simpa [evaluate, known, extracted, allowed] using actual)
      exact ⟨context, rfl, allowed, same.symm⟩
    · simp [evaluate, known, extracted, allowed] at actual

theorem repaired_no_783 (request event)
    (actual : evaluate approvedParser approved repaired request = .computed event) :
    ¬ OperatorPrecedenceLogicError (model approvedParser approved repaired request event actual) () := by
  rcases expression_event (parsed := ⟨intended, false⟩) rfl actual with ⟨context, _, _, same⟩
  cases same
  rintro ⟨_, tree, intended, inputs, result, _, _, precedence, _, _, _⟩
  exact Bool.noConfusion precedence.2

theorem mistaken_is_783 (request event)
    (actual : evaluate approvedParser approved mistaken request = .computed event) :
    OperatorPrecedenceLogicError (model approvedParser approved mistaken request event actual) () := by
  rcases expression_event (parsed := ⟨ExpressionPrecedenceProtocol.actual, true⟩) rfl actual with ⟨context, _, _, same⟩
  cases same
  refine ⟨trivial, ExpressionPrecedenceProtocol.actual, intended, context, _, ⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, by decide, ?_⟩
  exact ⟨⟨1, 1, 2⟩, rfl, by decide⟩

theorem sums_equal (context : Context) : denote sumLeft context = denote sumRight context := Nat.add_assoc _ _ _

theorem sums_no_783 (request event)
    (actual : evaluate approvedParser sums (.expression (some sumTokens)) request = .computed event) :
    ¬ OperatorPrecedenceLogicError
      (model approvedParser sums (.expression (some sumTokens)) request event actual) () := by
  rcases expression_event (parsed := ⟨sumLeft, true⟩) rfl actual with ⟨context, _, _, same⟩
  cases same
  rintro ⟨_, tree, intended, inputs, result, ⟨rfl, rfl, rfl⟩, rfl, _, _, _, ⟨witness, _, different⟩⟩
  exact different (sums_equal witness)

theorem repaired_available (context : Context) :
    evaluate approvedParser approved repaired ⟨1, some context.a, some context.b, some context.c⟩ =
      .computed ⟨⟨intended, false⟩, context, denote intended context⟩ := rfl

theorem constant_no_computation (parser environment value request event) :
    evaluate parser environment (.constant value) request ≠ .computed event := by intro impossible; cases impossible

theorem text_no_computation (parser environment tokens request event) :
    evaluate parser environment (.text tokens) request ≠ .computed event := by intro impossible; cases impossible

theorem execute_audit (operation request history) :
    (execute operation request history).2 = history ++ [⟨request.occurrence, summary (operation request)⟩] := rfl

end CWE.ExpressionPrecedenceProtocol
