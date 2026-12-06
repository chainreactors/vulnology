import Vulnology.CWE.ActiveDebugContent

namespace VulnologyTests.Proofs.ActiveDebugContent

theorem case_489_released_no_sensitive_content : (
open CWE in ∃ edition : DebugRelease Unit, ActiveDebugCode edition ∧ ¬ SensitiveInformationInDebuggingCode (DebugRelease.contentInsertion edition false) ()
) :=
CWE.DebugRelease.released_counter_without_sensitive_content

theorem case_489_content_without_release : (
open CWE in ∃ edition : DebugRelease Unit, SensitiveInformationInDebuggingCode (DebugRelease.contentInsertion edition true) () ∧ ¬ ActiveDebugCode edition
) :=
CWE.DebugRelease.inserted_content_in_unreleased_edition

end VulnologyTests.Proofs.ActiveDebugContent
