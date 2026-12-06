import Vulnology.Theories.Material
import Vulnology.CWE.JavaObjectMethod
import Vulnology.CWE.CloneResult
import Vulnology.Theories.CheckedAssessment

namespace CWE.JavaObjectMethod.Clones

structure Ref where
  site : Nat
  binding : Nat
  name : String
  deriving Lean.FromJson

inductive Operand where
  | fresh (site : Nat)
  | delegated (receiver site : Nat) (target : Symbol)
  | alias (ref : Ref)
  deriving Lean.FromJson

inductive Step where
  | declare (site : Nat) (name : String) (value : Operand)
  | assign (ref : Ref) (value : Operand)
  | discard (value : Operand)
  deriving Lean.FromJson

structure Report extends Header where
  steps : List Step
  returnSite : Nat
  returned : Operand
  deriving Lean.FromJson

structure Local where
  declaration : Nat
  name : String
  producer : Nat

private def lookup (locals : List Local) (ref : Ref) : Except Error Local := do
  let some localVar := locals.find? (·.declaration == ref.binding) | throw (.missingBinding ref.site)
  if ref.name != localVar.name then throw (.differentBinding ref.site)
  return localVar

structure Flow where
  prior : Nat
  locals : List Local
  delegated : List Nat

/-- Return the original producer and advance the cursor through the source
operand. Only a resolved superclass invocation adds a delegation result. -/
private def readOperand (r : Header) (source : String) (flow : Flow) (value : Operand) : Except Error (Nat × Flow) := do
  match value with
  | .fresh site =>
    r.token source flow.prior site "new"
    return (site, {flow with prior := site})
  | .delegated receiver site target =>
    if !target.valid || target.role != .cloneMethod then throw (.invalidSymbol site)
    r.token source flow.prior receiver "super"
    r.token source receiver site target.name
    return (site, {flow with prior := site, delegated := site :: flow.delegated})
  | .alias ref =>
    r.token source flow.prior ref.site ref.name
    let localVar ← lookup flow.locals ref
    return (localVar.producer, {flow with prior := ref.site})

private def advance (r : Header) (source : String) (flow : Flow) (step : Step) : Except Error Flow := do
  match step with
  | .declare site name value =>
    r.token source flow.prior site name
    if flow.locals.any (·.name == name) then throw (.differentBinding site)
    let (origin, next) ← readOperand r source {flow with prior := site} value
    return {next with locals := ⟨site, name, origin⟩ :: next.locals}
  | .assign ref value =>
    r.token source flow.prior ref.site ref.name
    let localVar ← lookup flow.locals ref
    let (origin, next) ← readOperand r source {flow with prior := ref.site} value
    let updated := {localVar with producer := origin}
    return {next with locals := updated :: (next.locals.filter (·.declaration != localVar.declaration))}
  | .discard value => return (← readOperand r source flow value).2

def inspect (r : Report) (source sr rr : String) (a : Option Approval) : Except Error (CloneBody Nat) := do
  r.check "witness-java-clone/1" source sr rr a
  if r.steps.length > 256 then throw .oversizedInventory
  let flow ← r.steps.foldlM (advance r.toHeader source) ⟨r.methodSite, [], []⟩
  r.token source flow.prior r.returnSite "return"
  let (origin, last) ← readOperand r.toHeader source {flow with prior := r.returnSite} r.returned
  return ⟨r.method.role == .cloneMethod, [⟨origin, last.delegated⟩]⟩

def assess (r source sr rr a) := (inspect r source sr rr a).map CloneBody.violated

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ CloneMethodWithoutSuperClone e :=
  CheckedAssessment.positive_iff _ _ _ CloneBody.correct

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ CloneMethodWithoutSuperClone e :=
  CheckedAssessment.negative_iff _ _ _ CloneBody.correct

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.JavaObjectMethod.Clones
