import Vulnology.CWE.ProcessLaunch

namespace VulnologyTests.Proofs.ProcessLaunch

theorem case_114_moved_untrusted_code : (
open CWE CWE.ProcessLaunch in (⟨true,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_114_fixed_source : (
open CWE CWE.ProcessLaunch in ¬ (⟨false,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_114_not_run : (
open CWE CWE.ProcessLaunch in ¬ (⟨true,true,false,true⟩ : Sample).finding
) :=
by decide

theorem case_114_trusted_target : (
open CWE CWE.ProcessLaunch in ¬ (⟨true,true,true,false⟩ : Sample).finding
) :=
by decide

theorem case_114_pinned_path : (
open CWE CWE.ProcessLaunch in ¬ pinned.finding
) :=
CWE.ProcessLaunch.pinned_path

theorem case_114_choice_without_execution : (
open CWE CWE.ProcessLaunch in ExternalControlOfFileNameOrPath ignoredChoice ∧ ¬ ProcessControl (⟨ignoredChoice,fun _ _ => False,fun _ => False⟩ : Model Unit Bool String)
) :=
CWE.ProcessLaunch.path_choice_without_execution

theorem case_114_to_73 : (
open CWE CWE.ProcessLaunch in ∀ {A C R : Type} {m : Model A C R}, ProcessControl m → ExternalControlOfFileNameOrPath m.control
) :=
CWE.ProcessLaunch.to_73

end VulnologyTests.Proofs.ProcessLaunch
