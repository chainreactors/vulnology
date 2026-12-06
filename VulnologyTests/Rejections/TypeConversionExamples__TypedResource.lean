import VulnologyTests.Assert
import VulnologyExamples.TypeConversionExamples
import Vulnology.Mod.TypedResource

namespace VulnologyTests.Rejections.TypeConversionExamples__TypedResource

-- type-conversion-unchecked-access-safety-overclaim
expect_proof_error
example : (
¬ CWE.IncompatibleTypedResourceAccess (CWE.TypedResourceExamples.badContext .allocation).model 0 (CWE.TypedResourceExamples.badAccessExecution .allocation)
) :=
CWE.TypedResourceProtocol.checked_context_excludes_typeConfusion (CWE.TypedResourceExamples.badContext .allocation) 0 (CWE.TypedResourceExamples.badAccessExecution .allocation)

-- type-conversion-cast-is-access-overclaim
expect_proof_error
example : (
(CWE.TypedResourceProtocol.uncheckedCast CWE.TypedResourceExamples.environment (CWE.TypedResourceExamples.wordState .allocation) CWE.TypedResourceExamples.badCast).2 = .accessed (CWE.TypedResourceExamples.badAccessExecution .allocation)
) :=
by rfl

-- type-conversion-same-type-is-compatible-overclaim
expect_proof_error
example : (
CWE.TypedResourceProtocol.compatibility CWE.TypedResourceExamples.environment CWE.TypedResourceExamples.recordResource CWE.TypedResourceExamples.incompatibleRecordView (.field 0) = .ok true
) :=
by rfl

-- type-conversion-different-types-are-always-incompatible-overclaim
expect_proof_error
example : (
CWE.IncompatibleTypedResourceAccess CWE.TypedResourceExamples.compatibleContext.model 0 CWE.TypedResourceExamples.differentTypeExecution
) :=
CWE.TypedResourceExamples.nonstructure_actual_access .allocation

-- type-conversion-same-address-is-same-lifetime-overclaim
expect_proof_error
example : (
(CWE.TypedResourceProtocol.uncheckedAccess CWE.TypedResourceExamples.environment CWE.TypedResourceExamples.reusedState ⟨CWE.TypedResourceExamples.wordPointer, .scalar⟩).2 = .accessed CWE.TypedResourceExamples.reusedExecution
) :=
by rfl

-- type-conversion-void-view-makes-nonstructure-target-overclaim
expect_proof_error
example : (
CWE.NonstructurePointerFieldAccess CWE.TypedResourceExamples.revealedContext.pointerModel 0 CWE.TypedResourceExamples.revealExecution CWE.TypedResourceExamples.revealedExecution
) :=
CWE.TypedResourceExamples.nonstructure_pointer_field_access .allocation

-- type-conversion-unknown-type-is-opaque-overclaim
expect_proof_error
example : (
CWE.TypedResourceProtocol.observePointer (some ⟨100, 1, none, none, none⟩) [] = (.ok ⟨100, 1, ⟨.opaque, none⟩, none⟩, [])
) :=
by rfl

-- type-conversion-missing-outcome-is-undefined-overclaim
expect_proof_error
example : (
(CWE.TypedResourceExamples.badContext .allocation).observeOutcome none [] = (.ok .undefined, [])
) :=
by rfl

-- type-conversion-unused-class-error-is-pillar-overclaim
expect_proof_error
example : (
CWE.IncorrectCalculation CWE.TypeConversionExamples.objectConversion.calculation 7
) :=
CWE.TypeConversionExamples.independent_complete_object_conversion_is_incorrect

end VulnologyTests.Rejections.TypeConversionExamples__TypedResource
