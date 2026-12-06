import Vulnology.CWE.BooleanExpression
import Vulnology.CWE.CalculationCore
import Vulnology.CWE.ControlAuditRuntime

/-! Closed mathematical Boolean source language over Nat. Source syntax is
validated into an AST; actual evaluation records that same AST, input and
result. Host-approved domains and complete raw errors are pinned separately
from reports. A literal expression is evaluated; returning a constant is not. -/
namespace CWE.BooleanExpressionProtocol

inductive Operand where
  | input | literal (value : Nat)
  deriving DecidableEq

inductive Expression where
  | literal (value : Bool) | equal (left right : Operand)
  | negate (expression : Expression) | both (left right : Expression) | either (left right : Expression)
  deriving DecidableEq

inductive Syntax where
  | literal (value : Bool) | equal (left right : Option Operand)
  | negate (expression : Syntax) | both (left right : Syntax) | either (left right : Syntax)
  | unknown
  deriving DecidableEq

inductive Failure where
  | missingSource | missingOperand | unsupportedExpression | missingInput | unapprovedInput | notExpression | denied
  deriving DecidableEq

def compile : Syntax → Except Failure Expression
  | .literal value => .ok (.literal value)
  | .equal (some left) (some right) => .ok (.equal left right)
  | .equal _ _ => .error .missingOperand
  | .negate expression => do pure (.negate (← compile expression))
  | .both left right => do pure (.both (← compile left) (← compile right))
  | .either left right => do pure (.either (← compile left) (← compile right))
  | .unknown => .error .unsupportedExpression

def operandValue : Operand → Nat → Nat
  | .input, input => input
  | .literal value, _ => value

def denote : Expression → Nat → Bool
  | .literal value, _ => value
  | .equal left right, input => operandValue left input == operandValue right input
  | .negate expression, input => !denote expression input
  | .both left right, input => denote left input && denote right input
  | .either left right, input => denote left input || denote right input

inductive Domain where
  | all | zero | positive | empty
  deriving DecidableEq

def admitted : Domain → Nat → Bool
  | .all, _ => true
  | .zero, input => input == 0
  | .positive, input => !(input == 0)
  | .empty, _ => false

structure Environment where
  domain : Domain
  deriving DecidableEq

def approved : Environment := ⟨.all⟩
def zeros : Environment := ⟨.zero⟩
def positives : Environment := ⟨.positive⟩
def emptyDomain : Environment := ⟨.empty⟩

structure Request where
  occurrence : Nat
  input : Option Nat
  deriving DecidableEq

inductive Program where
  | expression (source : Option Syntax) | constant (value : Bool) | reject
  deriving DecidableEq

def sourceParse : Program → Except Failure Expression
  | .expression none => .error .missingSource
  | .expression (some sourceSyntax) => compile sourceSyntax
  | _ => .error .notExpression

structure Event where
  expression : Expression
  input : Nat
  value : Bool
  deriving DecidableEq

inductive Evaluation where
  | computed (event : Event) | returned (value : Bool) | error (reason : Failure)
  deriving DecidableEq

def runExpression (environment : Environment) (expression : Expression) (request : Request) : Evaluation :=
  match request.input with
  | none => .error .missingInput
  | some input => if admitted environment.domain input then
      .computed ⟨expression,input,denote expression input⟩
    else .error .unapprovedInput

def evaluate (environment : Environment) (program : Program) (request : Request) : Evaluation :=
  match program with
  | .constant value => .returned value
  | .reject => .error .denied
  | .expression _ => match sourceParse program with
    | .error reason => .error reason
    | .ok expression => runExpression environment expression request

theorem from_parsed {program expression} (parsed : sourceParse program = .ok expression)
    (environment request) : evaluate environment program request = runExpression environment expression request := by
  cases program with
  | expression source => simp only [evaluate, parsed]
  | constant value => cases parsed
  | reject => cases parsed

inductive Reporting where
  | exact | erase | forge (value : Bool)
  deriving DecidableEq

structure Output where
  result : Evaluation
  reportedValue : Option Bool
  deriving DecidableEq

def actualValue : Evaluation → Option Bool
  | .computed event => some event.value
  | _ => none

def present (reporting : Reporting) (evaluation : Evaluation) : Output :=
  ⟨evaluation,match reporting with | .exact => actualValue evaluation | .erase => none | .forge value => some value⟩

inductive Summary where
  | computed | returned | error (reason : Failure)
  deriving DecidableEq

def summary (output : Output) : Summary :=
  match output.result with | .computed _ => .computed | .returned _ => .returned | .error reason => .error reason

abbrev Audit := AuditedEvaluation.Audit Summary
abbrev Operation := Request → Output

def execute (operation : Operation) (request : Request) (history : List Audit) : Output × List Audit :=
  AuditedEvaluation.record summary request.occurrence (operation request) history

def calculation (environment : Environment) (program : Program) : Calculation Request Event where
  inScope := fun request => ∃ input, request.input = some input ∧ admitted environment.domain input = true
  produced := fun request event => evaluate environment program request = .computed event
  correct := fun request event => ∃ expression input, sourceParse program = .ok expression ∧
    request.input = some input ∧ event = ⟨expression,input,denote expression input⟩
  consumed := fun _ _ _ => False

def model (environment : Environment) (program : Program) : BooleanExpressionEvaluation Unit Nat Expression where
  inScope := fun _ => True
  sourceExpression := fun _ expression => sourceParse program = .ok expression
  approvedInput := fun _ input => admitted environment.domain input = true
  evaluates := fun _ expression input value =>
    (calculation environment program).produced ⟨0,some input⟩ ⟨expression,input,value⟩

theorem always_iff {environment program expression}
    (parsed : sourceParse program = .ok expression) (value : Bool) :
    ExpressionAlwaysEvaluatesTo (model environment program) () value ↔
      (∃ input, admitted environment.domain input = true) ∧
      ∀ input, admitted environment.domain input = true → denote expression input = value := by
  constructor
  · rintro ⟨_, actual, source, nonempty, uniform⟩
    have same : expression = actual := Except.ok.inj (parsed.symm.trans source)
    subst actual
    refine ⟨nonempty,?_⟩
    intro input allowed
    have evaluated := (uniform input allowed).1
    change evaluate environment program ⟨0,some input⟩ = .computed ⟨expression,input,value⟩ at evaluated
    rw [from_parsed parsed] at evaluated
    simp only [runExpression,allowed,ite_true] at evaluated
    exact congrArg Event.value (Evaluation.computed.inj evaluated)
  · rintro ⟨nonempty,uniform⟩
    refine ⟨trivial,expression,parsed,nonempty,?_⟩
    intro input allowed
    change admitted environment.domain input = true at allowed
    have executed : evaluate environment program ⟨0,some input⟩ = .computed ⟨expression,input,value⟩ := by
      rw [from_parsed parsed]
      simp only [runExpression,allowed,ite_true,uniform input allowed]
    refine ⟨executed,?_⟩
    intro actual evaluated
    change evaluate environment program ⟨0,some input⟩ = .computed ⟨expression,input,actual⟩ at evaluated
    exact congrArg Event.value (Evaluation.computed.inj (evaluated.symm.trans executed))

def zeroSyntax : Syntax := .equal (some .input) (some (.literal 0))
def zeroExpression : Expression := .equal .input (.literal 0)
def trueSyntax : Syntax := .either zeroSyntax (.negate zeroSyntax)
def falseSyntax : Syntax := .both zeroSyntax (.negate zeroSyntax)
def tautology : Program := .expression (some trueSyntax)
def contradiction : Program := .expression (some falseSyntax)
def varying : Program := .expression (some zeroSyntax)
def trueExpression : Expression := .either zeroExpression (.negate zeroExpression)
def falseExpression : Expression := .both zeroExpression (.negate zeroExpression)

theorem true_denotation (input) : denote trueExpression input = true := by
  simp only [denote,trueExpression,zeroExpression,operandValue]
  cases (input == 0) <;> rfl

theorem false_denotation (input) : denote falseExpression input = false := by
  simp only [denote,falseExpression,zeroExpression,operandValue]
  cases (input == 0) <;> rfl

theorem tautology_is_571 : ExpressionAlwaysTrue (model approved tautology) () := by
  apply (always_iff (expression := trueExpression) rfl true).2
  exact ⟨⟨0,rfl⟩,fun input _ => true_denotation input⟩

theorem contradiction_is_570 : ExpressionAlwaysFalse (model approved contradiction) () := by
  apply (always_iff (expression := falseExpression) rfl false).2
  exact ⟨⟨0,rfl⟩,fun input _ => false_denotation input⟩

theorem varying_no_571 : ¬ ExpressionAlwaysTrue (model approved varying) () := by
  intro uniform
  have impossible := ((always_iff (expression := zeroExpression) rfl true).1 uniform).2 1 rfl
  cases impossible

theorem varying_no_570 : ¬ ExpressionAlwaysFalse (model approved varying) () := by
  intro uniform
  have impossible := ((always_iff (expression := zeroExpression) rfl false).1 uniform).2 0 rfl
  cases impossible

theorem zero_domain_is_571 : ExpressionAlwaysTrue (model zeros varying) () := by
  apply (always_iff (expression := zeroExpression) rfl true).2
  refine ⟨⟨0,rfl⟩,?_⟩
  intro input allowed
  exact allowed

theorem positive_domain_is_570 : ExpressionAlwaysFalse (model positives varying) () := by
  apply (always_iff (expression := zeroExpression) rfl false).2
  refine ⟨⟨1,rfl⟩,?_⟩
  intro input allowed
  change (!(input == 0)) = true at allowed
  change (input == 0) = false
  cases h : (input == 0) <;> simp_all

theorem empty_no_always (program value) :
    ¬ ExpressionAlwaysEvaluatesTo (model emptyDomain program) () value :=
  empty_domain_excludes_always (fun _ impossible => Bool.noConfusion impossible) value

theorem no_parsed_source_no_always (environment program)
    (absent : ∀ expression, sourceParse program ≠ .ok expression) (value) :
    ¬ ExpressionAlwaysEvaluatesTo (model environment program) () value := by
  rintro ⟨_,expression,source,_⟩
  exact absent expression source

theorem expression_available (environment program expression)
    (parsed : sourceParse program = .ok expression) (input : Nat)
    (allowed : admitted environment.domain input = true) :
    evaluate environment program ⟨1,some input⟩ = .computed ⟨expression,input,denote expression input⟩ := by
  rw [from_parsed parsed]
  simp only [runExpression,allowed,ite_true]

theorem execute_audit (operation request history) :
    (execute operation request history).2 = history ++ [⟨request.occurrence,summary (operation request)⟩] := rfl

end CWE.BooleanExpressionProtocol
