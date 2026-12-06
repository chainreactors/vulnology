import VulnologyExamples.StructuralCardinalityExamples

namespace VulnologyTests.Proofs.StructuralCardinalityExamples

theorem case_1043_distinct_fields_with_the_same_type : (
CWE.AggregateWithExcessiveNonPrimitiveMembers CWE.StructuralCardinalityExamples.aggregate 1
) :=
by decide

theorem case_1043_primitive_field_does_not_count : (
¬ CWE.AggregateWithExcessiveNonPrimitiveMembers CWE.StructuralCardinalityExamples.aggregate 2
) :=
by decide

theorem case_1043_unused_aggregate_does_not_qualify : (
¬ CWE.AggregateWithExcessiveNonPrimitiveMembers CWE.StructuralCardinalityExamples.unusedAggregate 0
) :=
by decide

theorem case_1043_preserve_missing_type : (
CWE.StructuralCardinalityExamples.unclassifiedAggregate.count = .error (.missingType 30)
) :=
rfl

theorem case_1043_preserve_ambiguous_type : (
CWE.StructuralCardinalityExamples.reclassifiedAggregate.count = .error (.ambiguousType 10)
) :=
rfl

theorem case_1048_count_external_object_identities : (
CWE.CallableWithExcessiveOutwardReferences CWE.StructuralCardinalityExamples.references 1
) :=
by decide

theorem case_1048_repeated_and_internal_references_do_not_count : (
¬ CWE.CallableWithExcessiveOutwardReferences CWE.StructuralCardinalityExamples.references 2
) :=
by decide

theorem case_1048_preserve_unresolved_reference : (
CWE.StructuralCardinalityExamples.unresolvedReference.targets = .error (.missingObject 5)
) :=
rfl

theorem case_1048_preserve_ambiguous_callable_context : (
CWE.StructuralCardinalityExamples.ambiguousContext.targets = .error (.ambiguousObject 0)
) :=
rfl

theorem case_1086_two_direct_derived_classes : (
CWE.ClassWithExcessiveChildClasses CWE.StructuralCardinalityExamples.hierarchy 0 1
) :=
by decide

theorem case_1086_transitive_and_duplicated_children_do_not_count : (
¬ CWE.ClassWithExcessiveChildClasses CWE.StructuralCardinalityExamples.hierarchy 0 2
) :=
by decide

theorem case_1086_other_base_is_counted_separately : (
¬ CWE.ClassWithExcessiveChildClasses CWE.StructuralCardinalityExamples.hierarchy 3 1
) :=
by decide

theorem case_1086_unresolved_inheritance_is_not_zero : (
CWE.StructuralCardinalityExamples.unresolvedHierarchy.directChildren 0 = none
) :=
by decide

theorem case_1086_cyclic_inheritance_is_incomplete : (
¬ CWE.StructuralCardinalityExamples.cyclicHierarchy.Complete 0
) :=
by decide

theorem case_1089_large_at_row_boundary : (
CWE.LargeDataTableWithExcessiveIndices CWE.StructuralCardinalityExamples.table CWE.StructuralCardinalityExamples.thresholds
) :=
by decide

theorem case_1089_smaller_table_does_not_qualify : (
¬ CWE.LargeDataTableWithExcessiveIndices CWE.StructuralCardinalityExamples.smallTable CWE.StructuralCardinalityExamples.thresholds
) :=
by decide

theorem case_1089_unused_table_does_not_qualify : (
¬ CWE.LargeDataTableWithExcessiveIndices CWE.StructuralCardinalityExamples.unusedTable CWE.StructuralCardinalityExamples.thresholds
) :=
by decide

theorem case_1089_index_equality_is_in_range : (
¬ CWE.LargeDataTableWithExcessiveIndices CWE.StructuralCardinalityExamples.atIndexLimit CWE.StructuralCardinalityExamples.thresholds
) :=
by decide

theorem case_1089_missing_rows_are_incomplete : (
¬ CWE.StructuralCardinalityExamples.missingRowCount.Complete
) :=
by decide

theorem case_1089_duplicate_index_identities_are_incomplete : (
¬ CWE.StructuralCardinalityExamples.duplicateIndex.Complete
) :=
by decide

end VulnologyTests.Proofs.StructuralCardinalityExamples
