import Vulnology.CWE.ProtectionStandardCheck

namespace VulnologyTests.Proofs.ProtectionStandardCheck

theorem case_358_check_required_for_defense : (
open CWE in ∀ {P T C Check Scenario Result Standard : Type} (s : StandardCheck.Model P Check Scenario Result Standard) (p : P) (m : Protection P T C) (t : T), m.required p t → (m.Covered p t → ∀ kind std check scenario actual, (s.design.behavior std).inScope p → (s.design.behavior std).specified p check scenario → s.design.required p check scenario kind std → s.securityRelevant p check scenario std → (s.design.behavior std).performs p check scenario actual → (s.behavior std).conforms p check scenario actual) → ImproperlyImplementedSecurityCheckForStandard s p → ProtectionMechanismFailure m p t
) :=
by intro P T C A B R S s p m t required necessary wrong; exact CWE.Protection.standard_failure required necessary wrong

theorem case_358_compensating_control : (
open CWE in ∀ {P Check Scenario Result Standard : Type} (s : StandardCheck.Model P Check Scenario Result Standard) (p : P), ImproperlyImplementedSecurityCheckForStandard s p → ∃ m : Protection P Unit Unit, ImproperlyImplementedSecurityCheckForStandard s p ∧ m.required p () ∧ ¬ ProtectionMechanismFailure m p ()
) :=
by intro P A B R S s p wrong; exact CWE.Protection.standard_with_effective_alternative wrong

end VulnologyTests.Proofs.ProtectionStandardCheck
