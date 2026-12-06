import VulnologyExamples.SecurityConstantsExamples

namespace VulnologyTests.Proofs.SecurityConstantsExamples

theorem case_547_critical_literal : (
CWE.UseOfHardCodedSecurityRelevantConstants [CWE.SecurityConstants.Examples.inlineRole] CWE.SecurityConstants.Examples.critical
) :=
by decide

theorem case_547_named_constant : (
¬ CWE.UseOfHardCodedSecurityRelevantConstants [CWE.SecurityConstants.Examples.namedRole] CWE.SecurityConstants.Examples.critical
) :=
by decide

theorem case_547_non_critical_literal : (
¬ CWE.UseOfHardCodedSecurityRelevantConstants [CWE.SecurityConstants.Examples.inlineRole] (fun _ => False)
) :=
by decide

theorem case_547_other_sites_criticality : (
¬ CWE.UseOfHardCodedSecurityRelevantConstants [CWE.SecurityConstants.Examples.displayRole] CWE.SecurityConstants.Examples.critical
) :=
by decide

theorem case_547_mixed_inventory : (
CWE.UseOfHardCodedSecurityRelevantConstants [CWE.SecurityConstants.Examples.displayRole, CWE.SecurityConstants.Examples.namedRole, CWE.SecurityConstants.Examples.inlineRole] CWE.SecurityConstants.Examples.critical
) :=
by decide

theorem case_547_empty_inventory : (
¬ CWE.UseOfHardCodedSecurityRelevantConstants ([] : List (CWE.LiteralConstants.Use Nat String String)) CWE.SecurityConstants.Examples.critical
) :=
by decide

theorem case_547_security_without_evolution : (
CWE.UseOfHardCodedSecurityRelevantConstants [CWE.SecurityConstants.Examples.inlineRole] CWE.SecurityConstants.Examples.critical ∧ ¬ CWE.InsufficientUseOfSymbolicConstants [CWE.SecurityConstants.Examples.inlineRole] (fun _ => False)
) :=
by decide

theorem case_547_evolution_without_security : (
CWE.InsufficientUseOfSymbolicConstants [CWE.SecurityConstants.Examples.inlineRole] CWE.SecurityConstants.Examples.critical ∧ ¬ CWE.UseOfHardCodedSecurityRelevantConstants [CWE.SecurityConstants.Examples.inlineRole] (fun _ => False)
) :=
by decide

end VulnologyTests.Proofs.SecurityConstantsExamples
