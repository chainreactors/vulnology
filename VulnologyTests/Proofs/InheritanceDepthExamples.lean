import VulnologyExamples.InheritanceDepthExamples

namespace VulnologyTests.Proofs.InheritanceDepthExamples

theorem case_1074_longest_branch_not_total_ancestor_count : (
CWE.DirectInheritance.Examples.hierarchy.depth 4 = .ok 2
) :=
rfl

theorem case_1074_root_has_zero_inheritance_levels : (
CWE.DirectInheritance.Examples.hierarchy.depth 0 = .ok 0
) :=
rfl

theorem case_1074_cyclic_hierarchy_is_incomplete : (
CWE.DirectInheritance.Examples.cyclic.depth 4 = .error (.incompleteHierarchy 4)
) :=
rfl

theorem case_1074_unresolved_base_is_incomplete : (
CWE.DirectInheritance.Examples.unresolved.depth 4 = .error (.incompleteHierarchy 4)
) :=
rfl

end VulnologyTests.Proofs.InheritanceDepthExamples
