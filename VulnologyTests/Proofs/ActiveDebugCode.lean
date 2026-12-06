import Vulnology.CWE.ActiveDebugCode

namespace VulnologyTests.Proofs.ActiveDebugCode

theorem case_489_enabled_before_selection : (
open CWE in ActiveDebugCode (⟨true, [⟨0,true,true,false⟩]⟩ : DebugRelease Nat)
) :=
by decide

theorem case_489_active_in_release : (
open CWE in ActiveDebugCode (⟨true, [⟨0,true,false,true⟩]⟩ : DebugRelease Nat)
) :=
by decide

theorem case_489_disabled_in_release : (
open CWE in ¬ ActiveDebugCode (⟨true, [⟨0,true,false,false⟩]⟩ : DebugRelease Nat)
) :=
by decide

theorem case_489_unreleased_debug_build : (
open CWE in ¬ ActiveDebugCode (⟨false, [⟨0,true,true,true⟩]⟩ : DebugRelease Nat)
) :=
by decide

theorem case_489_different_site_activity : (
open CWE in ¬ ActiveDebugCode (⟨true, [⟨0,true,false,false⟩,⟨1,false,true,true⟩]⟩ : DebugRelease Nat)
) :=
by decide

theorem case_489_no_included_sites : (
open CWE in ¬ ActiveDebugCode (⟨true, []⟩ : DebugRelease Nat)
) :=
by decide

theorem case_489_same_included_site : (
open CWE in ∀ {L : Type} (edition : DebugRelease L), ActiveDebugCode edition ↔ edition.released = true ∧ ∃ s ∈ edition.sites, s.debugging = true ∧ (s.enabled = true ∨ s.active = true)
) :=
@CWE.DebugRelease.active_iff

end VulnologyTests.Proofs.ActiveDebugCode
