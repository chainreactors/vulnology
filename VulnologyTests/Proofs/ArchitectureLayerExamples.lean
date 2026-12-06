import VulnologyExamples.ArchitectureLayerExamples

namespace VulnologyTests.Proofs.ArchitectureLayerExamples

theorem case_1044_count_below_approved_minimum : (
CWE.ArchitectureWithNumberOfHorizontalLayersOutsideOfExpectedRange CWE.ArchitectureLayerExamples.tooFew CWE.ArchitectureLayerExamples.threeOrFour
) :=
by decide

theorem case_1044_count_above_approved_maximum : (
CWE.ArchitectureWithNumberOfHorizontalLayersOutsideOfExpectedRange CWE.ArchitectureLayerExamples.tooMany CWE.ArchitectureLayerExamples.threeOrFour
) :=
by decide

theorem case_1044_count_at_inclusive_minimum : (
¬ CWE.ArchitectureWithNumberOfHorizontalLayersOutsideOfExpectedRange CWE.ArchitectureLayerExamples.baseline CWE.ArchitectureLayerExamples.threeOrFour
) :=
by decide

theorem case_1044_count_at_inclusive_maximum : (
¬ CWE.ArchitectureWithNumberOfHorizontalLayersOutsideOfExpectedRange CWE.ArchitectureLayerExamples.baseline CWE.ArchitectureLayerExamples.exactThree
) :=
by decide

theorem case_1054_real_downward_layer_skip : (
CWE.InvocationOfControlElementAtUnnecessarilyDeepHorizontalLayer CWE.ArchitectureLayerExamples.crossLayer
) :=
by decide

theorem case_1054_adjacent_upward_same_and_utility_calls : (
¬ CWE.InvocationOfControlElementAtUnnecessarilyDeepHorizontalLayer CWE.ArchitectureLayerExamples.baseline
) :=
by decide

theorem case_1092_two_different_layers_one_control : (
CWE.UseOfSameInvokableControlElementInMultipleArchitecturalLayers CWE.ArchitectureLayerExamples.crossLayer
) :=
by decide

theorem case_1092_distinct_callees_are_not_one_control : (
¬ CWE.UseOfSameInvokableControlElementInMultipleArchitecturalLayers CWE.ArchitectureLayerExamples.distinctTargets
) :=
by decide

theorem case_1092_two_callers_in_one_layer_are_not_cross_layer_use : (
¬ CWE.UseOfSameInvokableControlElementInMultipleArchitecturalLayers CWE.ArchitectureLayerExamples.baseline
) :=
by decide

theorem case_1092_shared_utility_can_still_be_cross_layer_use : (
CWE.UseOfSameInvokableControlElementInMultipleArchitecturalLayers CWE.ArchitectureLayerExamples.sharedUtility ∧ ¬ CWE.InvocationOfControlElementAtUnnecessarilyDeepHorizontalLayer CWE.ArchitectureLayerExamples.sharedUtility
) :=
by decide

theorem architecture_unknown_call_endpoint_is_incomplete : (
¬ CWE.ArchitectureLayers.Manifest.Complete CWE.ArchitectureLayerExamples.undeclaredControl
) :=
by decide

theorem architecture_unknown_endpoint_remains_unresolved : (
CWE.ArchitectureLayerExamples.undeclaredControl.skipsLayer 0 9 = none ∧ CWE.ArchitectureLayerExamples.undeclaredControl.reusedControl (0, 9) (1, 9) = none
) :=
by decide

theorem architecture_utility_call_is_resolved_without_a_horizontal_skip : (
CWE.ArchitectureLayerExamples.baseline.skipsLayer 0 3 = some false
) :=
by decide

theorem architecture_unknown_layer_placement_is_incomplete : (
¬ CWE.ArchitectureLayers.Manifest.Complete CWE.ArchitectureLayerExamples.undeclaredLayer
) :=
by decide

theorem architecture_ambiguous_control_placement_is_incomplete : (
¬ CWE.ArchitectureLayers.Manifest.Complete CWE.ArchitectureLayerExamples.ambiguousPlacement
) :=
by decide

theorem architecture_duplicate_horizontal_layer_is_incomplete : (
¬ CWE.ArchitectureLayers.Manifest.Complete CWE.ArchitectureLayerExamples.duplicateLayer ∧ CWE.ArchitectureLayerExamples.duplicateLayer.layerOf 2 = none
) :=
by decide

end VulnologyTests.Proofs.ArchitectureLayerExamples
