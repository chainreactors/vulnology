import Vulnology.CWE.StandardCheck

namespace VulnologyTests.Proofs.StandardCheck

theorem case_358_no_observed_implementation : (
open CWE CWE.StandardCheck in ∀ {C Check S Result Standard : Type} {m : Model C Check S Result Standard} {c : C}, (∀ standard check s actual, ¬ (m.design.behavior standard).performs c check s actual) → ¬ ImproperlyImplementedSecurityCheckForStandard m c
) :=
CWE.StandardCheck.no_observation

theorem case_358_security_relevance_required : (
open CWE CWE.StandardCheck in ∀ {C Check S Result Standard : Type} {m : Model C Check S Result Standard} {c : C}, (∀ check s standard, ¬ m.securityRelevant c check s standard) → ¬ ImproperlyImplementedSecurityCheckForStandard m c
) :=
CWE.StandardCheck.no_security_check

theorem case_358_caller_governs_standard : (
open CWE CWE.StandardCheck in ∀ {C Check S Result Standard : Type} {m : Model C Check S Result Standard} {c : C}, ∀ {governs : C → Check → S → CallerSpecification.Origin → Standard → Prop}, (∀ check s kind standard, m.design.required c check s kind standard → ∃ origin, governs c check s origin standard) → ImproperlyImplementedSecurityCheckForStandard m c → ImproperFollowingOfSpecificationByCaller (m.caller governs) c
) :=
CWE.StandardCheck.caller_violation

end VulnologyTests.Proofs.StandardCheck
