import Vulnology.CWE.MessageIntegrity

namespace VulnologyTests.Proofs.MessageIntegrity

theorem case_354_missing_or_wrong_comparison : (
open CWE in ∀ {E M V : Type} (v : InputValidation (E × M × V)) (e : E), ImproperIntegrityCheckValueValidation v e ↔ ∃ m c, v.Applies (e, m, c) ∧ (v.site.check (e, m, c) = none ∨ ∃ b, v.site.check (e, m, c) = some b ∧ ¬ Decision.Agrees (v.property (e, m, c)) b)
) :=
CWE.integrityValue_failure_iff_missing_or_wrong

theorem case_924_protected_deliveries : (
open CWE in ∀ {E C P M A : Type} {m : ChannelIntegrity E C P M A} {e : E}, (∀ c p msg, m.established e c p → m.received e c p msg → ∀ a, m.possible e c p msg a → m.admitted e c p msg a → m.unmodified e c p msg a) → ¬ InsufficientChannelMessageIntegrity m e
) :=
CWE.protected_deliveries_exclude_channel_failure

theorem case_353_whole_message_check : (
open CWE in ∀ {P K : Type} (carried : P → Prop) (implemented : K → Prop) (covers : K → P → Prop), MissingIntegrityCheckSupport (TransmissionIntegrity.forMessage carried implemented covers) () ↔ ∀ check, implemented check → ∃ part, carried part ∧ ¬ covers check part
) :=
CWE.TransmissionIntegrity.missing_message_check_iff

theorem case_353_separate_packet_checks : (
open CWE in (∀ part : Bool, ∃ check : Bool, check = part) ∧ MissingIntegrityCheckSupport (TransmissionIntegrity.forMessage (fun _ : Bool => True) (fun _ : Bool => True) (· = ·)) ()
) :=
open CWE in by
  refine ⟨fun part => ⟨part, rfl⟩, (TransmissionIntegrity.missing_message_check_iff ..).mpr ?_⟩
  intro check _
  exact ⟨!check, trivial, by cases check <;> decide⟩

end VulnologyTests.Proofs.MessageIntegrity
