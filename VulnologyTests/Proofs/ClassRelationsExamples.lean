import VulnologyExamples.ClassRelationsExamples

namespace VulnologyTests.Proofs.ClassRelationsExamples

theorem case_1062_direct_child : (
CWE.ParentClassWithReferencesToChildClass CWE.ClassRelations.Examples.hierarchy [CWE.ClassRelations.Examples.direct] 0
) :=
by decide

theorem case_1062_strict_indirect_descendant : (
CWE.ParentClassWithReferencesToChildClass CWE.ClassRelations.Examples.hierarchy [CWE.ClassRelations.Examples.indirect] 0
) :=
by decide

theorem case_1062_unrelated_class : (
¬ CWE.ParentClassWithReferencesToChildClass CWE.ClassRelations.Examples.hierarchy [CWE.ClassRelations.Examples.unrelated] 0
) :=
by decide

theorem case_1062_ancestor_is_not_child : (
¬ CWE.ParentClassWithReferencesToChildClass CWE.ClassRelations.Examples.hierarchy [CWE.ClassRelations.Examples.reversed] 1
) :=
by decide

theorem case_1062_self_is_not_descendant : (
¬ CWE.ParentClassWithReferencesToChildClass CWE.ClassRelations.Examples.hierarchy [CWE.ClassRelations.Examples.self] 0
) :=
by decide

theorem case_1062_unresolved_target : (
¬ CWE.ParentClassWithReferencesToChildClass CWE.ClassRelations.Examples.hierarchy [CWE.ClassRelations.Examples.absent] 0
) :=
by decide

theorem case_1062_incomplete_hierarchy_is_not_evidence : (
¬ CWE.ParentClassWithReferencesToChildClass CWE.ClassRelations.Examples.incomplete [CWE.ClassRelations.Examples.direct] 0
) :=
by decide

theorem case_1090_direct_access_to_another_class : (
CWE.MethodContainingAccessOfMemberFromAnotherClass [CWE.ClassRelations.Examples.cross] 10
) :=
by decide

theorem case_1090_own_class : (
¬ CWE.MethodContainingAccessOfMemberFromAnotherClass [CWE.ClassRelations.Examples.own] 10
) :=
by decide

theorem case_1090_another_method : (
¬ CWE.MethodContainingAccessOfMemberFromAnotherClass [CWE.ClassRelations.Examples.cross] 11
) :=
by decide

theorem case_1090_no_access_is_not_cross_class_access : (
¬ CWE.MethodContainingAccessOfMemberFromAnotherClass ([] : List (CWE.ClassRelations.DataMemberAccess Nat Nat Nat Nat)) 10
) :=
by decide

end VulnologyTests.Proofs.ClassRelationsExamples
