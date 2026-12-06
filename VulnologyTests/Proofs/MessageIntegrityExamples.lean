import VulnologyExamples.MessageIntegrityExamples

namespace VulnologyTests.Proofs.MessageIntegrityExamples

theorem case_354_erroneous_and_correct_decisions : (
open CWE CWE.IntegrityExamples in ImproperIntegrityCheckValueValidation (receiver False (some true)) () ∧ ImproperIntegrityCheckValueValidation (receiver True (some false)) () ∧ ¬ ImproperIntegrityCheckValueValidation (receiver False (some false)) ()
) :=
CWE.IntegrityExamples.comparison_errors

theorem case_354_bound_unusual_condition : (
open CWE CWE.IntegrityExamples in ImproperExceptionalConditionCheck (exceptionCheck True) ()
) :=
CWE.IntegrityExamples.missing_check_transfers

theorem case_354_ordinary_condition : (
open CWE CWE.IntegrityExamples in ImproperIntegrityCheckValueValidation (receiver False none) () ∧ ¬ ImproperExceptionalConditionCheck (exceptionCheck False) ()
) :=
CWE.IntegrityExamples.missing_check_without_unusual_condition

end VulnologyTests.Proofs.MessageIntegrityExamples
