import Vulnology.CWE.FunctionArgumentsProtocol

namespace CWE.FunctionArgumentsExamples

open FunctionArgumentsProtocol

def ordinary : Request := ⟨41, some (.number 3), some (.number 7), some (.number 3),
  some (.number 4), some (.flag true), some .opaque⟩

def source : Argument := ⟨.number 3, .numeric, some .source, .source⟩
def destination : Argument := ⟨.number 7, .numeric, some .destination, .destination⟩
def mirror : Argument := ⟨.number 3, .numeric, some .mirror, .other⟩
def flag : Argument := ⟨.flag true, .boolean, some .flag, .other⟩
def changed : Argument := ⟨.number 4, .numeric, some .source, .source⟩
def literal : Argument := ⟨.number 3, .numeric, none, .literal⟩

def normalExpressions : List Expression := [.variable (some .source), .variable (some .destination)]
def checked : Program := .checkedInvoke .transfer normalExpressions
def unchecked : Program := .invoke .transfer normalExpressions
def tooFew : Program := .invoke .transfer [.variable (some .source)]
def tooMany : Program := .invoke .transfer (normalExpressions ++ [.variable (some .source)])
def wrongType : Program := .invoke .transfer [.variable (some .flag), .variable (some .destination)]
def wrongReference : Program := .invoke .transfer [.variable (some .mirror), .variable (some .destination)]
def reversed : Program := .invoke .orderOnly [.variable (some .destination), .variable (some .source)]
def changedRequest : Request := { ordinary with source := some (.number 4) }

def normalEvent : Invocation ordinary := ⟨.transfer, [source, destination]⟩
def countEvent : Invocation ordinary := ⟨.transfer, [source]⟩
def extraEvent : Invocation ordinary := ⟨.transfer, [source, destination, source]⟩
def typeEvent : Invocation ordinary := ⟨.transfer, [flag, destination]⟩
def referenceEvent : Invocation ordinary := ⟨.transfer, [mirror, destination]⟩
def orderEvent : Invocation ordinary := ⟨.orderOnly, [destination, source]⟩
def valueEvent : Invocation changedRequest := ⟨.transfer, [changed, destination]⟩

abbrev normalModel := model approvedRegistry unchecked ordinary normalEvent rfl
abbrev countModel := model approvedRegistry tooFew ordinary countEvent rfl
abbrev extraModel := model approvedRegistry tooMany ordinary extraEvent rfl
abbrev typeModel := model approvedRegistry wrongType ordinary typeEvent rfl
abbrev referenceModel := model approvedRegistry wrongReference ordinary referenceEvent rfl
abbrev orderModel := model approvedRegistry reversed ordinary orderEvent rfl
abbrev valueModel := model approvedRegistry unchecked changedRequest valueEvent rfl

theorem normal_correct : ¬ FunctionCallWithIncorrectlySpecifiedArguments normalModel () := by
  rw [incorrect_iff]
  decide

theorem checked_calls_correct (request invocation)
    (actual : evaluate approvedRegistry checked request = .called invocation) :
    ¬ FunctionCallWithIncorrectlySpecifiedArguments (model approvedRegistry checked request invocation actual) () :=
  checked_no_628 actual

theorem count_wrong : FunctionCallWithIncorrectNumberOfArguments countModel () := by
  apply (defect_iff _).mpr
  simp [FunctionArguments.WrongCount, model, approvedRegistry, countEvent, countAllowed]

theorem type_wrong : FunctionCallWithIncorrectArgumentType typeModel () := by
  apply (defect_iff _).mpr
  simp [FunctionArguments.WrongType, model, typeEvent, formalAllows, approvedRegistry, slotAt,
    sourceSlot, destinationSlot, typeAllowed, flag, destination]

theorem value_wrong : FunctionCallWithIncorrectlySpecifiedArgumentValue valueModel () := by
  apply (defect_iff _).mpr
  simp [FunctionArguments.WrongValue, model, valueEvent, formalAllows, approvedRegistry, slotAt,
    sourceSlot, destinationSlot, valueAllowed, changed, destination]

theorem reference_wrong : FunctionCallWithIncorrectVariableOrReferenceAsArgument referenceModel () := by
  apply (defect_iff _).mpr
  simp [FunctionArguments.WrongReference, model, referenceEvent, formalAllows, approvedRegistry, slotAt,
    sourceSlot, destinationSlot, referenceAllowed, mirror, destination]

theorem order_wrong : FunctionCallWithIncorrectlySpecifiedArguments orderModel () := by
  rw [incorrect_iff]
  decide

theorem normal_refines : normalModel.Refines := refines _ _ _ _ _

theorem value_not_reference : ¬ FunctionCallWithIncorrectVariableOrReferenceAsArgument valueModel () := by
  change ¬ valueModel.ObservedDefect () (valueModel.WrongReference ())
  rw [defect_iff]
  simp [FunctionArguments.WrongReference, model, valueEvent, formalAllows, approvedRegistry, slotAt,
    sourceSlot, destinationSlot, referenceAllowed, changed, destination]

theorem reference_not_value : ¬ FunctionCallWithIncorrectlySpecifiedArgumentValue referenceModel () := by
  change ¬ referenceModel.ObservedDefect () (referenceModel.WrongValue ())
  rw [defect_iff]
  simp [FunctionArguments.WrongValue, model, referenceEvent, formalAllows, approvedRegistry, slotAt,
    sourceSlot, destinationSlot, valueAllowed, mirror, destination]

theorem same_value_wrong_reference : mirror.value = source.value ∧ mirror.reference ≠ source.reference ∧
    FunctionCallWithIncorrectVariableOrReferenceAsArgument referenceModel () :=
  ⟨rfl, by decide, reference_wrong⟩

end CWE.FunctionArgumentsExamples
