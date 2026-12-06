import Vulnology.Mod.FunctionUse

/-! Argument correctness concerns one actual invocation, its actual callee and
ordered actual operands. Reuse FunctionUse's invocation/environment/execution
boundary, without requiring interface admissibility: an invalid call can occur.
The independently approved complete contract is not a union of CWE leaves.
Runtime types, values and variable/reference provenance are separate facts. -/
namespace CWE

structure FunctionArguments (Call : Type u) (Function : Type v) (Argument : Type w)
    (Environment : Type x) (Outcome : Type y) (Tag : Type z) (Value : Type a) (Reference : Type b) where
  use : FunctionUse Call Function (List Argument) Environment Outcome
  typeOf : Argument → Tag
  valueOf : Argument → Value
  referenceOf : Argument → Option Reference
  correct : Call → Function → List Argument → Prop
  countAllowed : Call → Function → Nat → Prop
  typeAllowed : Call → Function → Nat → Tag → Prop
  valueAllowed : Call → Function → Nat → Value → Prop
  referenceAllowed : Call → Function → Nat → Reference → Prop

abbrev FunctionArguments.Invoked
    (m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference)
    (call : Call) (function : Function) (arguments : List Argument) (environment : Environment) (outcome : Outcome) : Prop :=
  m.use.InvokedWith call function arguments environment outcome

abbrev FunctionArguments.WrongCount
    (m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference)
    (call : Call) (function : Function) (arguments : List Argument) : Prop :=
  ¬ m.countAllowed call function arguments.length

abbrev FunctionArguments.WrongType
    (m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference)
    (call : Call) (function : Function) (arguments : List Argument) : Prop :=
  ∃ entry ∈ arguments.zipIdx, ¬ m.typeAllowed call function entry.2 (m.typeOf entry.1)

abbrev FunctionArguments.WrongValue
    (m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference)
    (call : Call) (function : Function) (arguments : List Argument) : Prop :=
  ∃ entry ∈ arguments.zipIdx, ¬ m.valueAllowed call function entry.2 (m.valueOf entry.1)

abbrev FunctionArguments.WrongReference
    (m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference)
    (call : Call) (function : Function) (arguments : List Argument) : Prop :=
  ∃ entry ∈ arguments.zipIdx, ∃ reference,
    m.referenceOf entry.1 = some reference ∧ ¬ m.referenceAllowed call function entry.2 reference

/-- Refinement is an explicit approval obligation, not a definition of the
complete contract. The latter may additionally require order or relationships
between operands that none of the four specialized predicates describes. -/
structure FunctionArguments.Refines
    (m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference) : Prop where
  count : ∀ call function arguments, m.correct call function arguments →
    ¬ m.WrongCount call function arguments
  types : ∀ call function arguments, m.correct call function arguments →
    ¬ m.WrongType call function arguments
  values : ∀ call function arguments, m.correct call function arguments →
    ¬ m.WrongValue call function arguments
  references : ∀ call function arguments, m.correct call function arguments →
    ¬ m.WrongReference call function arguments

abbrev FunctionArguments.ObservedDefect
    (m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference) (call : Call)
    (defect : Function → List Argument → Prop) : Prop :=
  m.use.ObservedWith call defect

def FunctionCallWithIncorrectlySpecifiedArguments
    (m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference) (call : Call) : Prop :=
  m.ObservedDefect call (fun function arguments => ¬ m.correct call function arguments)

def FunctionCallWithIncorrectNumberOfArguments
    (m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference) (call : Call) : Prop :=
  m.ObservedDefect call (m.WrongCount call)

def FunctionCallWithIncorrectArgumentType
    (m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference) (call : Call) : Prop :=
  m.ObservedDefect call (m.WrongType call)

def FunctionCallWithIncorrectlySpecifiedArgumentValue
    (m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference) (call : Call) : Prop :=
  m.ObservedDefect call (m.WrongValue call)

def FunctionCallWithIncorrectVariableOrReferenceAsArgument
    (m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference) (call : Call) : Prop :=
  m.ObservedDefect call (m.WrongReference call)

theorem wrongCount_implies_incorrectArguments
    {m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference}
    (approval : m.Refines) {call} (wrong : FunctionCallWithIncorrectNumberOfArguments m call) :
    FunctionCallWithIncorrectlySpecifiedArguments m call := by
  rcases wrong with ⟨scope, function, arguments, environment, outcome, invoked, defect⟩
  exact ⟨scope, function, arguments, environment, outcome, invoked,
    fun correct => approval.count call function arguments correct defect⟩

theorem wrongType_implies_incorrectArguments
    {m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference}
    (approval : m.Refines) {call} (wrong : FunctionCallWithIncorrectArgumentType m call) :
    FunctionCallWithIncorrectlySpecifiedArguments m call := by
  rcases wrong with ⟨scope, function, arguments, environment, outcome, invoked, defect⟩
  exact ⟨scope, function, arguments, environment, outcome, invoked,
    fun correct => approval.types call function arguments correct defect⟩

theorem wrongValue_implies_incorrectArguments
    {m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference}
    (approval : m.Refines) {call} (wrong : FunctionCallWithIncorrectlySpecifiedArgumentValue m call) :
    FunctionCallWithIncorrectlySpecifiedArguments m call := by
  rcases wrong with ⟨scope, function, arguments, environment, outcome, invoked, defect⟩
  exact ⟨scope, function, arguments, environment, outcome, invoked,
    fun correct => approval.values call function arguments correct defect⟩

theorem wrongReference_implies_incorrectArguments
    {m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference}
    (approval : m.Refines) {call} (wrong : FunctionCallWithIncorrectVariableOrReferenceAsArgument m call) :
    FunctionCallWithIncorrectlySpecifiedArguments m call := by
  rcases wrong with ⟨scope, function, arguments, environment, outcome, invoked, defect⟩
  exact ⟨scope, function, arguments, environment, outcome, invoked,
    fun correct => approval.references call function arguments correct defect⟩

end CWE
