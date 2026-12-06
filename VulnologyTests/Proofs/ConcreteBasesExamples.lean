import VulnologyExamples.ConcreteBasesExamples

namespace VulnologyTests.Proofs.ConcreteBasesExamples

theorem case_1055_pair_with_abstract_base : (
CWE.MultipleInheritanceFromConcreteClasses CWE.DirectInheritance.ConcreteExamples.classified 3
) :=
by decide

theorem case_1055_indirect_ancestors_do_not_count : (
¬ CWE.MultipleInheritanceFromConcreteClasses CWE.DirectInheritance.ConcreteExamples.classified 4
) :=
by decide

theorem case_1055_known_pair_with_unclassified_third_base : (
CWE.MultipleInheritanceFromConcreteClasses CWE.DirectInheritance.ConcreteExamples.unknownAbstract 3 ∧ CWE.DirectInheritance.ConcreteExamples.unknownAbstract.concreteBases 3 = .error (.unclassified 0)
) :=
by exact ⟨by decide, rfl⟩

theorem case_1055_ambiguous_kind_does_not_count : (
¬ CWE.MultipleInheritanceFromConcreteClasses CWE.DirectInheritance.ConcreteExamples.ambiguousSecond 3 ∧ CWE.DirectInheritance.ConcreteExamples.ambiguousSecond.concreteBases 3 = .error (.ambiguousClassification 2)
) :=
by exact ⟨by decide, rfl⟩

end VulnologyTests.Proofs.ConcreteBasesExamples
