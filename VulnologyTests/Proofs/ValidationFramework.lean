import Vulnology.CWE.ValidationFramework

namespace VulnologyTests.Proofs.ValidationFramework

theorem case_1173_no_framework_provided : (
open CWE in ∀ {I F U : Type} (m : ValidationFramework.Model I F U) (i : I), (∀ f provider, ¬ m.provided i provider f) → ¬ ImproperUseOfValidationFramework m i
) :=
by intro I F U m i none; exact CWE.ValidationFramework.absent_provider none

theorem case_1173_no_observed_use : (
open CWE in ∀ {I F U : Type} (m : ValidationFramework.Model I F U) (i : I), (∀ f actual, ¬ m.observed i f actual) → ¬ ImproperUseOfValidationFramework m i
) :=
by intro I F U m i unknown; exact CWE.ValidationFramework.no_observation unknown

theorem case_1173_result_handling : (
open CWE CWE.ValidationFramework in ImproperUseOfValidationFramework (one true (some (true, false)) (fun use : Bool × Bool => use.1 = true ∧ use.2 = true)) ()
) :=
(CWE.ValidationFramework.one_iff _ _ _).mpr (by simp)

theorem case_1173_observed_omission : (
open CWE in ∀ {I F U : Type} (m : ValidationFramework.Model I F U) (i : I) (f : F) (provider : ValidationFramework.Provider), m.received i → m.provided i provider f → m.applicable i f → m.observed i f none → ImproperUseOfValidationFramework m i
) :=
by intro I F U m i f provider received provided applies skipped; exact CWE.ValidationFramework.observed_omission received provided applies skipped

end VulnologyTests.Proofs.ValidationFramework
