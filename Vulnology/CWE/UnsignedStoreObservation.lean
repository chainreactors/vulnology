import Vulnology.Theories.Material
import Vulnology.Theories.IntegerStoreSource
import Vulnology.CWE.IntegerRange

namespace CWE.UnsignedStore

open IntegerStoreSource (Operation)

/-- Pre/post observations concern the same storage throughout a single defined
evaluation, without an intervening write. The report binds the expression. -/
structure Observation where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  occurrence : Nat
  expression : SourceByteSpan
  completed : Option Bool
  defined : Option Bool
  stable : Option Bool
  before : Option Int
  after : Option Int
  amount : Option Int
  deriving DecidableEq, Lean.FromJson

inductive Failure where
  | wrongEnvironmentFormat | wrongEnvironmentScope | differentUsage | differentOccurrence | differentExpression
  | unknownCompletion | notCompleted | unknownEvaluation | undefinedEvaluation | unknownStability | unstableOperation
  | unknownBefore | unknownAfter | unknownAmount | unexpectedAmount | unsupportedInteger | inconsistentResult
  deriving DecidableEq

def Observation.check (o : Observation) (format : String) (input : SourcePolicy.Invocation)
    (expression : SourceByteSpan) : Except Failure Unit := do
  if o.format != format then throw .wrongEnvironmentFormat
  if o.scope != input.toScope then throw .wrongEnvironmentScope
  if o.usage != input.usage then throw .differentUsage
  if o.occurrence != input.occurrence then throw .differentOccurrence
  if o.expression != expression then throw .differentExpression
  let completed ← CheckedInput.require .unknownCompletion o.completed
  if !completed then throw .notCompleted
  let defined ← CheckedInput.require .unknownEvaluation o.defined
  if !defined then throw .undefinedEvaluation
  let stable ← CheckedInput.require .unknownStability o.stable
  if !stable then throw .unstableOperation

def readUnsigned (value : Int) : Except Failure Int :=
  if 0 ≤ value ∧ value ≤ IntegerRange.unsigned64.upper then .ok value else .error .unsupportedInteger

structure Update (operation : Operation) where
  before : Int
  after : Int
  amount : Int
  stored : after = IntegerRange.unsigned64.wrap (operation.exact before amount)

def Observation.readUpdate (o : Observation) (operation : Operation) : Except Failure (Update operation) := do
  let before ← CheckedInput.require .unknownBefore o.before >>= readUnsigned
  let after ← CheckedInput.require .unknownAfter o.after >>= readUnsigned
  let amount ← if operation.hasAmount then
    CheckedInput.require .unknownAmount o.amount >>= readUnsigned
  else do
    if o.amount.isSome then throw .unexpectedAmount
    pure 1
  if stored : after = IntegerRange.unsigned64.wrap (operation.exact before amount) then
    return ⟨before, after, amount, stored⟩
  else throw .inconsistentResult

end CWE.UnsignedStore
