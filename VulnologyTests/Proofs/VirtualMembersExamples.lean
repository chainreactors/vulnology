import VulnologyExamples.VirtualMembersExamples

namespace VulnologyTests.Proofs.VirtualMembersExamples

theorem case_1045_implicit_destructor_remains_virtual : (
CWE.VirtualMembers.Examples.observations.interpret.toOption.map (fun m => (m.traitsFor 2).toOption) = some (some ⟨true, true, false⟩)
) :=
rfl

theorem case_1045_override_is_an_own_virtual_destructor : (
CWE.VirtualMembers.Examples.observations.interpret.toOption.map (fun m => (m.traitsFor 3).toOption) = some (some ⟨true, true, true⟩)
) :=
rfl

theorem case_1079_non_polymorphic_class_may_be_a_parent : (
∃ m ∈ CWE.VirtualMembers.Examples.observations.interpret.toOption, CWE.ParentWithoutVirtualDestructor m 4
) :=
by decide

theorem case_1079_missing_traits_do_not_imply_missing_destructor : (
¬ CWE.ParentWithoutVirtualDestructor CWE.VirtualMembers.Examples.missingTraits 1 ∧ CWE.VirtualMembers.Examples.missingTraits.traitsFor 1 = .error (.missingTraits 1)
) :=
by exact ⟨by decide, rfl⟩

theorem case_1087_virtual_function_without_a_child : (
∃ m ∈ CWE.VirtualMembers.Examples.observations.interpret.toOption, CWE.VirtualMethodWithoutVirtualDestructor m 5
) :=
by decide

theorem case_1087_contradictory_traits_do_not_count : (
¬ CWE.VirtualMethodWithoutVirtualDestructor CWE.VirtualMembers.Examples.contradictory 1 ∧ CWE.VirtualMembers.Examples.contradictory.traitsFor 1 = .error (.inconsistentTraits 1)
) :=
by exact ⟨by decide, rfl⟩

end VulnologyTests.Proofs.VirtualMembersExamples
