import Vulnology.CWE.FunctionArgumentsProtocol

namespace CWE.FunctionArgumentsProtocol

/-- Each component projects one constraint of the same approved signature and
actual operand list. The complete contract remains independently defined. -/
inductive Component where
  | count | types | values | references
  deriving DecidableEq

/-- A literal has no variable/reference identity. It cannot become a witness
for a wrong observed reference, even when the whole contract requires one. -/
def observedReferenceAllowed (slot : Slot) (argument : Argument) : Bool :=
  match argument.reference with
  | none => true
  | some reference => referenceAllowed slot (some reference)

def Component.allowed (component : Component) (signature : Signature) (arguments : List Argument) : Bool :=
  match component with
  | .count => countAllowed signature arguments.length
  | .types => formalSlotsAllow signature arguments (fun slot operand => typeAllowed slot operand.typeTag)
  | .values => formalSlotsAllow signature arguments (fun slot operand => valueAllowed slot operand.value)
  | .references => formalSlotsAllow signature arguments observedReferenceAllowed

def Component.meaning (component : Component)
    (m : FunctionArguments Call Function Operand Environment Outcome TypeTag Content Reference) (call : Call) : Prop :=
  match component with
  | .count => FunctionCallWithIncorrectNumberOfArguments m call
  | .types => FunctionCallWithIncorrectArgumentType m call
  | .values => FunctionCallWithIncorrectlySpecifiedArgumentValue m call
  | .references => FunctionCallWithIncorrectVariableOrReferenceAsArgument m call

theorem Component.implies_arguments (component : Component)
    {m : FunctionArguments Call Function Operand Environment Outcome TypeTag Content Reference}
    (approved : m.Refines) {call} (wrong : component.meaning m call) :
    FunctionCallWithIncorrectlySpecifiedArguments m call := by
  cases component with
  | count => exact wrongCount_implies_incorrectArguments approved wrong
  | types => exact wrongType_implies_incorrectArguments approved wrong
  | values => exact wrongValue_implies_incorrectArguments approved wrong
  | references => exact wrongReference_implies_incorrectArguments approved wrong

private theorem observedReference_formalAllows (registry callee index operand) :
    formalAllows registry callee index (fun slot => observedReferenceAllowed slot operand) ↔
      ∀ reference, operand.reference = some reference →
        formalAllows registry callee index (fun slot => referenceAllowed slot (some reference)) := by
  cases present : operand.reference with
  | none => simp [formalAllows, observedReferenceAllowed, present]
  | some reference => simp [formalAllows, observedReferenceAllowed, present]

/-- The executable component is equivalent to its existing CWE predicate for
the same actual invocation. Missing registry information is not supplied here:
the caller must present the exact approved signature. -/
theorem Component.approved_iff (component : Component)
    {registry program request invocation actual signature}
    (approved : registry invocation.callee = some signature) :
    component.meaning (model registry program request invocation actual) () ↔
      component.allowed signature invocation.arguments ≠ true := by
  cases component with
  | count =>
    change (model registry program request invocation actual).ObservedDefect () _ ↔ _
    rw [defect_iff]
    simp [FunctionArguments.WrongCount, model, approved, Component.allowed]
  | types =>
    change (model registry program request invocation actual).ObservedDefect () _ ↔ _
    rw [defect_iff]
    exact formalSlotsReject_iff (arguments := invocation.arguments)
      (test := fun slot operand => typeAllowed slot operand.typeTag) approved
  | values =>
    change (model registry program request invocation actual).ObservedDefect () _ ↔ _
    rw [defect_iff]
    exact formalSlotsReject_iff (arguments := invocation.arguments)
      (test := fun slot operand => valueAllowed slot operand.value) approved
  | references =>
    change (model registry program request invocation actual).ObservedDefect () _ ↔ _
    rw [defect_iff]
    change (∃ entry ∈ invocation.arguments.zipIdx, ∃ reference,
      entry.1.reference = some reference ∧ ¬ formalAllows registry invocation.callee entry.2
        (fun slot => referenceAllowed slot (some reference))) ↔
      formalSlotsAllow signature invocation.arguments observedReferenceAllowed ≠ true
    rw [← formalSlotsReject_iff approved]
    simp only [observedReference_formalAllows, Classical.not_forall, exists_prop]

end CWE.FunctionArgumentsProtocol
