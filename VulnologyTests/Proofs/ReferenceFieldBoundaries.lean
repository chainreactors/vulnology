import Vulnology.CWE.ReferenceFieldBoundaries

namespace VulnologyTests.Proofs.ReferenceFieldBoundaries

theorem case_582_intentional_grant : (
open CWE CWE.ReferenceFieldExamples in ArrayDeclaredPublicFinalAndStatic array ∧ ¬ IncorrectCriticalResourcePermissions permitted ()
) :=
CWE.ReferenceFieldExamples.intentional_grant

theorem case_607_expected_mutation : (
open CWE CWE.ReferenceFieldExamples in PublicStaticFinalFieldReferencesMutableObject array ∧ ¬ ModificationOfAssumedImmutableData changing True (array.after ())
) :=
CWE.ReferenceFieldExamples.expected_mutation

end VulnologyTests.Proofs.ReferenceFieldBoundaries
