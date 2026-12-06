import Vulnology.CWE.WindowMessages

namespace VulnologyTests.Proofs.WindowMessages

theorem case_422_unfiltered_control : (
open CWE CWE.WindowMessages in (⟨true,true,true,true,false⟩ : Sample).finding
) :=
by decide

theorem case_422_verified_sender : (
open CWE CWE.WindowMessages in ¬ (⟨true,true,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_422_undeliverable : (
open CWE CWE.WindowMessages in ¬ (⟨true,true,true,false,false⟩ : Sample).finding
) :=
by decide

theorem case_422_no_control : (
open CWE CWE.WindowMessages in ¬ (⟨true,true,false,true,false⟩ : Sample).finding
) :=
by decide

theorem case_422_ordinary_process : (
open CWE CWE.WindowMessages in TrustOfSystemEventData ordinaryProcess.model.trust () ∧ ¬ ordinaryProcess.finding
) :=
CWE.WindowMessages.ordinary_process

theorem case_422_to_360 : (
open CWE CWE.WindowMessages in ∀ {E L S : Type} {m : Model E L S}, UnprotectedWindowsMessagingChannel m → ∃ e, TrustOfSystemEventData m.trust e
) :=
CWE.WindowMessages.to_360

end VulnologyTests.Proofs.WindowMessages
