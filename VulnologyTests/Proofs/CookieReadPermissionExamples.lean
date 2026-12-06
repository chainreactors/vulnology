import VulnologyExamples.CookieReadPermissionExamples

namespace VulnologyTests.Proofs.CookieReadPermissionExamples

theorem case_1004_and_732_critical_cookie_grants_read : (
open CWE CWE.CookieSecurity CWE.CookieSecurity.ReadAssignmentExamples in SensitiveCookieWithoutHttpOnly cookie () ∧
      IncorrectCriticalResourcePermissions (cookie.readPermissions (assignment (some issued) true false)) ()
) :=
@CWE.CookieSecurity.ReadAssignmentExamples.installedGrant

theorem case_1004_no_installation_record : (
open CWE CWE.CookieSecurity CWE.CookieSecurity.ReadAssignmentExamples in SensitiveCookieWithoutHttpOnly cookie () ∧
      ¬ IncorrectCriticalResourcePermissions (cookie.readPermissions (assignment none true false)) ()
) :=
@CWE.CookieSecurity.ReadAssignmentExamples.noInstallation

theorem case_1004_sensitive_noncritical_cookie : (
open CWE CWE.CookieSecurity CWE.CookieSecurity.ReadAssignmentExamples in SensitiveCookieWithoutHttpOnly cookie () ∧
      ¬ IncorrectCriticalResourcePermissions (cookie.readPermissions (assignment (some issued) false false)) ()
) :=
@CWE.CookieSecurity.ReadAssignmentExamples.noncriticalTarget

theorem case_1004_authorized_script_read : (
open CWE CWE.CookieSecurity CWE.CookieSecurity.ReadAssignmentExamples in SensitiveCookieWithoutHttpOnly cookie () ∧
      ¬ IncorrectCriticalResourcePermissions (cookie.readPermissions (assignment (some issued) true true)) ()
) :=
@CWE.CookieSecurity.ReadAssignmentExamples.approvedRead

end VulnologyTests.Proofs.CookieReadPermissionExamples
