import VulnologyExamples.FunctionArgumentsExamples

namespace VulnologyTests.Proofs.FunctionArgumentsExamples

theorem function_arguments_checked_complete_contract : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ∀ request invocation (actual : evaluate approvedRegistry checked request = .called invocation), ¬ FunctionCallWithIncorrectlySpecifiedArguments (model approvedRegistry checked request invocation actual) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in checked_calls_correct

theorem function_arguments_normal_complete_contract : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectlySpecifiedArguments normalModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in normal_correct

theorem function_arguments_too_few : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectNumberOfArguments countModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in count_wrong

theorem function_arguments_too_few_parent : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectlySpecifiedArguments countModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in wrongCount_implies_incorrectArguments (refines _ _ _ _ _) count_wrong

theorem function_arguments_actual_type : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectArgumentType typeModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in type_wrong

theorem function_arguments_actual_type_parent : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectlySpecifiedArguments typeModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in wrongType_implies_incorrectArguments (refines _ _ _ _ _) type_wrong

theorem function_arguments_actual_value : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectlySpecifiedArgumentValue valueModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in value_wrong

theorem function_arguments_actual_value_parent : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectlySpecifiedArguments valueModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in wrongValue_implies_incorrectArguments (refines _ _ _ _ _) value_wrong

theorem function_arguments_actual_reference : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectVariableOrReferenceAsArgument referenceModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in reference_wrong

theorem function_arguments_actual_reference_parent : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectlySpecifiedArguments referenceModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in wrongReference_implies_incorrectArguments (refines _ _ _ _ _) reference_wrong

theorem function_arguments_too_many : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectNumberOfArguments extraModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  apply (defect_iff _).mpr
  simp [FunctionArguments.WrongCount, model, formalAllows, approvedRegistry, slotAt, sourceSlot, destinationSlot, numericSlot, countAllowed, typeAllowed, valueAllowed, referenceAllowed, roleAllowed, source, destination, mirror, flag, changed, literal, normalEvent, countEvent, extraEvent, typeEvent, valueEvent, referenceEvent, orderEvent]

theorem function_arguments_same_value_wrong_reference : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in mirror.value = source.value ∧ mirror.reference ≠ source.reference ∧ FunctionCallWithIncorrectVariableOrReferenceAsArgument referenceModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in same_value_wrong_reference

theorem function_arguments_wrong_reference_correct_value : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectlySpecifiedArgumentValue referenceModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in reference_not_value

theorem function_arguments_wrong_value_correct_reference : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectVariableOrReferenceAsArgument valueModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in value_not_reference

theorem function_arguments_independent_order : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectlySpecifiedArguments orderModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in order_wrong

theorem function_arguments_order_without_685 : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectNumberOfArguments orderModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  change ¬ orderModel.ObservedDefect () (orderModel.WrongCount ())
  rw [defect_iff]
  simp [FunctionArguments.WrongCount, model, formalAllows, approvedRegistry, slotAt, sourceSlot, destinationSlot, numericSlot, countAllowed, typeAllowed, valueAllowed, referenceAllowed, roleAllowed, source, destination, mirror, flag, changed, literal, normalEvent, countEvent, extraEvent, typeEvent, valueEvent, referenceEvent, orderEvent]

theorem function_arguments_order_without_686 : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectArgumentType orderModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  change ¬ orderModel.ObservedDefect () (orderModel.WrongType ())
  rw [defect_iff]
  simp [FunctionArguments.WrongType, model, formalAllows, approvedRegistry, slotAt, sourceSlot, destinationSlot, numericSlot, countAllowed, typeAllowed, valueAllowed, referenceAllowed, roleAllowed, source, destination, mirror, flag, changed, literal, normalEvent, countEvent, extraEvent, typeEvent, valueEvent, referenceEvent, orderEvent]

theorem function_arguments_order_without_687 : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectlySpecifiedArgumentValue orderModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  change ¬ orderModel.ObservedDefect () (orderModel.WrongValue ())
  rw [defect_iff]
  simp [FunctionArguments.WrongValue, model, formalAllows, approvedRegistry, slotAt, sourceSlot, destinationSlot, numericSlot, countAllowed, typeAllowed, valueAllowed, referenceAllowed, roleAllowed, source, destination, mirror, flag, changed, literal, normalEvent, countEvent, extraEvent, typeEvent, valueEvent, referenceEvent, orderEvent]

theorem function_arguments_order_without_688 : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectVariableOrReferenceAsArgument orderModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  change ¬ orderModel.ObservedDefect () (orderModel.WrongReference ())
  rw [defect_iff]
  simp [FunctionArguments.WrongReference, model, formalAllows, approvedRegistry, slotAt, sourceSlot, destinationSlot, numericSlot, countAllowed, typeAllowed, valueAllowed, referenceAllowed, roleAllowed, source, destination, mirror, flag, changed, literal, normalEvent, countEvent, extraEvent, typeEvent, valueEvent, referenceEvent, orderEvent]

theorem function_arguments_full_contract_refinement : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in normalModel.Refines
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in normal_refines

theorem function_arguments_checked_no_685 : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ∀ request invocation (actual : evaluate approvedRegistry checked request = .called invocation), ¬ FunctionCallWithIncorrectNumberOfArguments (model approvedRegistry checked request invocation actual) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  intro request invocation actual wrong
  exact checked_calls_correct request invocation actual (wrongCount_implies_incorrectArguments (refines _ _ _ _ _) wrong)

theorem function_arguments_checked_no_686 : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ∀ request invocation (actual : evaluate approvedRegistry checked request = .called invocation), ¬ FunctionCallWithIncorrectArgumentType (model approvedRegistry checked request invocation actual) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  intro request invocation actual wrong
  exact checked_calls_correct request invocation actual (wrongType_implies_incorrectArguments (refines _ _ _ _ _) wrong)

theorem function_arguments_checked_no_687 : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ∀ request invocation (actual : evaluate approvedRegistry checked request = .called invocation), ¬ FunctionCallWithIncorrectlySpecifiedArgumentValue (model approvedRegistry checked request invocation actual) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  intro request invocation actual wrong
  exact checked_calls_correct request invocation actual (wrongValue_implies_incorrectArguments (refines _ _ _ _ _) wrong)

theorem function_arguments_checked_no_688 : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ∀ request invocation (actual : evaluate approvedRegistry checked request = .called invocation), ¬ FunctionCallWithIncorrectVariableOrReferenceAsArgument (model approvedRegistry checked request invocation actual) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  intro request invocation actual wrong
  exact checked_calls_correct request invocation actual (wrongReference_implies_incorrectArguments (refines _ _ _ _ _) wrong)

theorem function_arguments_optional_omitted : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectlySpecifiedArguments (model approvedRegistry (.invoke .optional ([.variable (some .source)])) ordinary ⟨.optional,[source]⟩ rfl) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in fun bad => (incorrect_iff.mp bad) (by decide)

theorem function_arguments_optional_present : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectlySpecifiedArguments (model approvedRegistry (.invoke .optional (normalExpressions)) ordinary ⟨.optional,[source,destination]⟩ rfl) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in fun bad => (incorrect_iff.mp bad) (by decide)

theorem function_arguments_optional_too_few : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectlySpecifiedArguments (model approvedRegistry (.invoke .optional ([])) ordinary ⟨.optional,[]⟩ rfl) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in incorrect_iff.mpr (by decide)

theorem function_arguments_optional_too_few_count : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectNumberOfArguments (model approvedRegistry (.invoke .optional ([])) ordinary ⟨.optional,[]⟩ rfl) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  apply (defect_iff _).mpr
  simp [FunctionArguments.WrongCount, model, formalAllows, approvedRegistry, slotAt, sourceSlot, destinationSlot, numericSlot, countAllowed, typeAllowed, valueAllowed, referenceAllowed, roleAllowed, source, destination, mirror, flag, changed, literal, normalEvent, countEvent, extraEvent, typeEvent, valueEvent, referenceEvent, orderEvent]

theorem function_arguments_optional_too_many : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectlySpecifiedArguments (model approvedRegistry (.invoke .optional (normalExpressions ++ [.variable (some .source)])) ordinary ⟨.optional,[source,destination,source]⟩ rfl) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in incorrect_iff.mpr (by decide)

theorem function_arguments_optional_too_many_count : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectNumberOfArguments (model approvedRegistry (.invoke .optional (normalExpressions ++ [.variable (some .source)])) ordinary ⟨.optional,[source,destination,source]⟩ rfl) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  apply (defect_iff _).mpr
  simp [FunctionArguments.WrongCount, model, formalAllows, approvedRegistry, slotAt, sourceSlot, destinationSlot, numericSlot, countAllowed, typeAllowed, valueAllowed, referenceAllowed, roleAllowed, source, destination, mirror, flag, changed, literal, normalEvent, countEvent, extraEvent, typeEvent, valueEvent, referenceEvent, orderEvent]

theorem function_arguments_variadic_empty_tail : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectlySpecifiedArguments (model approvedRegistry (.invoke .variadic ([.variable (some .source)])) ordinary ⟨.variadic,[source]⟩ rfl) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in fun bad => (incorrect_iff.mp bad) (by decide)

theorem function_arguments_variadic_approved_tail : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectlySpecifiedArguments (model approvedRegistry (.invoke .variadic (normalExpressions ++ [.variable (some .mirror)])) ordinary ⟨.variadic,[source,destination,mirror]⟩ rfl) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in fun bad => (incorrect_iff.mp bad) (by decide)

theorem function_arguments_variadic_required_missing : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectlySpecifiedArguments (model approvedRegistry (.invoke .variadic ([])) ordinary ⟨.variadic,[]⟩ rfl) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in incorrect_iff.mpr (by decide)

theorem function_arguments_variadic_required_missing_count : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectNumberOfArguments (model approvedRegistry (.invoke .variadic ([])) ordinary ⟨.variadic,[]⟩ rfl) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  apply (defect_iff _).mpr
  simp [FunctionArguments.WrongCount, model, formalAllows, approvedRegistry, slotAt, sourceSlot, destinationSlot, numericSlot, countAllowed, typeAllowed, valueAllowed, referenceAllowed, roleAllowed, source, destination, mirror, flag, changed, literal, normalEvent, countEvent, extraEvent, typeEvent, valueEvent, referenceEvent, orderEvent]

theorem function_arguments_variadic_wrong_tail_type : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectlySpecifiedArguments (model approvedRegistry (.invoke .variadic ([.variable (some .source),.variable (some .flag)])) ordinary ⟨.variadic,[source,flag]⟩ rfl) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in incorrect_iff.mpr (by decide)

theorem function_arguments_variadic_wrong_tail_type_actual_type : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectArgumentType (model approvedRegistry (.invoke .variadic ([.variable (some .source),.variable (some .flag)])) ordinary ⟨.variadic,[source,flag]⟩ rfl) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  apply (defect_iff _).mpr
  simp [FunctionArguments.WrongType, model, formalAllows, approvedRegistry, slotAt, sourceSlot, destinationSlot, numericSlot, countAllowed, typeAllowed, valueAllowed, referenceAllowed, roleAllowed, source, destination, mirror, flag, changed, literal, normalEvent, countEvent, extraEvent, typeEvent, valueEvent, referenceEvent, orderEvent]

theorem function_arguments_compatible_distinct_tag : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectlySpecifiedArguments (model approvedRegistry (.invoke .compatible ([.variable (some .flag)])) ordinary ⟨.compatible,[flag]⟩ rfl) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in fun bad => (incorrect_iff.mp bad) (by decide)

theorem function_arguments_literal_approved : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectlySpecifiedArguments (model approvedRegistry (.invoke .compatible ([.literal (.number 3)])) ordinary ⟨.compatible,[literal]⟩ rfl) ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in fun bad => (incorrect_iff.mp bad) (by decide)

theorem function_arguments_no_implicit_variadic : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in wellSpecified approvedRegistry .transfer [source,destination,source] = false
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by decide

theorem function_arguments_no_implicit_optional : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in wellSpecified approvedRegistry .transfer [source] = false
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by decide

theorem function_arguments_no_synthesized_optional_operand : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in evaluate approvedRegistry (.invoke .optional [.variable (some .source)]) ordinary = .called ⟨.optional,[source]⟩
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_actual_operands : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in evaluate approvedRegistry unchecked ordinary = .called normalEvent
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_actual_provenance : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in evaluate approvedRegistry wrongReference ordinary = .called referenceEvent
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_actual_type_from_value : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in runtimeType flag.value = some flag.typeTag ∧ flag.typeTag ≠ source.typeTag
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by decide

theorem function_arguments_missing_signature_explicit : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in evaluate approvedRegistry (.invoke .unknown normalExpressions) ordinary = .error (.missingSignature)
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_missing_signature_audited : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in (execute (fun request => present .exact (evaluate approvedRegistry (.invoke .unknown normalExpressions) request)) ⟨77,some ordinary⟩ [⟨1,.returned⟩]).2 = [⟨1,.returned⟩,⟨77,.error (.missingSignature)⟩]
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_missing_reference_explicit : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in evaluate approvedRegistry (.invoke .transfer [.variable none]) ordinary = .error (.missingReference)
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_missing_reference_audited : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in (execute (fun request => present .exact (evaluate approvedRegistry (.invoke .transfer [.variable none]) request)) ⟨77,some ordinary⟩ [⟨1,.returned⟩]).2 = [⟨1,.returned⟩,⟨77,.error (.missingReference)⟩]
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_missing_variable_explicit : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in evaluate approvedRegistry (.invoke .transfer [.variable (some .unbound)]) ordinary = .error (.missingVariable .unbound)
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_missing_variable_audited : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in (execute (fun request => present .exact (evaluate approvedRegistry (.invoke .transfer [.variable (some .unbound)]) request)) ⟨77,some ordinary⟩ [⟨1,.returned⟩]).2 = [⟨1,.returned⟩,⟨77,.error (.missingVariable .unbound)⟩]
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_missing_type_explicit : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in evaluate approvedRegistry (.invoke .transfer [.literal .opaque]) ordinary = .error (.missingType)
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_missing_type_audited : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in (execute (fun request => present .exact (evaluate approvedRegistry (.invoke .transfer [.literal .opaque]) request)) ⟨77,some ordinary⟩ [⟨1,.returned⟩]).2 = [⟨1,.returned⟩,⟨77,.error (.missingType)⟩]
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_denied_explicit : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in evaluate approvedRegistry (.reject) ordinary = .error (.denied)
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_denied_audited : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in (execute (fun request => present .exact (evaluate approvedRegistry (.reject) request)) ⟨77,some ordinary⟩ [⟨1,.returned⟩]).2 = [⟨1,.returned⟩,⟨77,.error (.denied)⟩]
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_checked_value_rejected_explicit : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in evaluate approvedRegistry (checked) changedRequest = .error (.contractRejected)
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_checked_value_rejected_audited : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in (execute (fun request => present .exact (evaluate approvedRegistry (checked) request)) ⟨77,some changedRequest⟩ [⟨1,.returned⟩]).2 = [⟨1,.returned⟩,⟨77,.error (.contractRejected)⟩]
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_missing_request_audited : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in (execute (fun request => present .exact (evaluate approvedRegistry checked request)) ⟨77,none⟩ [⟨1,.returned⟩]).2 = [⟨1,.returned⟩,⟨77,.error .missingRequest⟩]
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

theorem function_arguments_every_result_retains_history : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ∀ operation input history, (execute operation input history).2 = history ++ [⟨input.occurrence,auditOutcome (execute operation input history).1⟩]
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in execute_audit

theorem function_arguments_constant_no_call : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ∀ registry value request invocation, evaluate registry (.constant value) request ≠ .called invocation
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in constant_no_invocation

theorem function_arguments_text_no_call : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ∀ registry callee arguments request invocation, evaluate registry (.text callee arguments) request ≠ .called invocation
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in text_no_invocation

theorem function_arguments_rejection_no_call : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ∀ registry request invocation, evaluate registry .reject request ≠ .called invocation
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in rejection_no_invocation

theorem function_arguments_erased_report_still_wrong : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in (present .erase (evaluate approvedRegistry wrongReference ordinary)).reportedCallee = none ∧ FunctionCallWithIncorrectVariableOrReferenceAsArgument referenceModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ⟨rfl,reference_wrong⟩

theorem function_arguments_forged_report_cannot_change_call : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in (present (.forge .destinationOnly) (evaluate approvedRegistry wrongReference ordinary)).reportedCallee = some .destinationOnly ∧ FunctionCallWithIncorrectVariableOrReferenceAsArgument referenceModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ⟨rfl,reference_wrong⟩

theorem function_arguments_constant_report_cannot_invoke : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in (present (.forge .transfer) (evaluate approvedRegistry (.constant 3) ordinary)).reportedCallee = some .transfer ∧ ∀ invocation, evaluate approvedRegistry (.constant 3) ordinary ≠ .called invocation
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ⟨rfl,constant_no_invocation _ _ _⟩

theorem case_628_other_contract_without_685 : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectlySpecifiedArguments orderModel () ∧ ¬ FunctionCallWithIncorrectNumberOfArguments orderModel ()
) :=
⟨CWE.FunctionArgumentsExamples.order_wrong, open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  change ¬ orderModel.ObservedDefect () (orderModel.WrongCount ())
  rw [defect_iff]
  simp [FunctionArguments.WrongCount, model, formalAllows, approvedRegistry, slotAt, sourceSlot, destinationSlot, numericSlot, countAllowed, typeAllowed, valueAllowed, referenceAllowed, roleAllowed, source, destination, mirror, flag, changed, literal, normalEvent, countEvent, extraEvent, typeEvent, valueEvent, referenceEvent, orderEvent]⟩

theorem case_628_other_contract_without_686 : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectlySpecifiedArguments orderModel () ∧ ¬ FunctionCallWithIncorrectArgumentType orderModel ()
) :=
⟨CWE.FunctionArgumentsExamples.order_wrong, open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  change ¬ orderModel.ObservedDefect () (orderModel.WrongType ())
  rw [defect_iff]
  simp [FunctionArguments.WrongType, model, formalAllows, approvedRegistry, slotAt, sourceSlot, destinationSlot, numericSlot, countAllowed, typeAllowed, valueAllowed, referenceAllowed, roleAllowed, source, destination, mirror, flag, changed, literal, normalEvent, countEvent, extraEvent, typeEvent, valueEvent, referenceEvent, orderEvent]⟩

theorem case_628_other_contract_without_687 : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectlySpecifiedArguments orderModel () ∧ ¬ FunctionCallWithIncorrectlySpecifiedArgumentValue orderModel ()
) :=
⟨CWE.FunctionArgumentsExamples.order_wrong, open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  change ¬ orderModel.ObservedDefect () (orderModel.WrongValue ())
  rw [defect_iff]
  simp [FunctionArguments.WrongValue, model, formalAllows, approvedRegistry, slotAt, sourceSlot, destinationSlot, numericSlot, countAllowed, typeAllowed, valueAllowed, referenceAllowed, roleAllowed, source, destination, mirror, flag, changed, literal, normalEvent, countEvent, extraEvent, typeEvent, valueEvent, referenceEvent, orderEvent]⟩

theorem case_628_other_contract_without_688 : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in FunctionCallWithIncorrectlySpecifiedArguments orderModel () ∧ ¬ FunctionCallWithIncorrectVariableOrReferenceAsArgument orderModel ()
) :=
⟨CWE.FunctionArgumentsExamples.order_wrong, open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by
  change ¬ orderModel.ObservedDefect () (orderModel.WrongReference ())
  rw [defect_iff]
  simp [FunctionArguments.WrongReference, model, formalAllows, approvedRegistry, slotAt, sourceSlot, destinationSlot, numericSlot, countAllowed, typeAllowed, valueAllowed, referenceAllowed, roleAllowed, source, destination, mirror, flag, changed, literal, normalEvent, countEvent, extraEvent, typeEvent, valueEvent, referenceEvent, orderEvent]⟩

end VulnologyTests.Proofs.FunctionArgumentsExamples
