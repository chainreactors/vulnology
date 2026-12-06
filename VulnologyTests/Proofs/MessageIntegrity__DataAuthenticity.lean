import Vulnology.CWE.MessageIntegrity
import Vulnology.CWE.DataAuthenticity

namespace VulnologyTests.Proofs.MessageIntegrity__DataAuthenticity

theorem case_353_to_345_receipt_without_a_supported_origin_check : (
open CWE in ∀ {E P K R : Type} (protocol : TransmissionIntegrity E P K) (auth : DataAuthenticity R)
    (delivered : E → P → R → Prop) e,
  (∀ p, protocol.uses e p → ∃ r, delivered e p r ∧ auth.accepts r ∧ ¬ auth.valid r) →
  (∀ p r, delivered e p r → auth.verification.Applies r ∧
    (auth.verification.Correct r → ∃ k, protocol.verifiesInTransit p k)) →
  (∀ p r, delivered e p r → ¬ auth.valid r → auth.rejectedWithAdequateVerification r) →
  MissingIntegrityCheckSupport protocol e → ∃ p r, delivered e p r ∧ InsufficientVerificationOfDataAuthenticity auth r
) :=
by
  intro E P K R protocol auth delivered e observed supports control
  rintro ⟨_, p, used, absent⟩
  obtain ⟨r, receipt, accepted, invalid⟩ := observed p used
  obtain ⟨required, depends⟩ := supports p r receipt
  exact ⟨p, r, receipt, required, fun correct => absent (depends correct), accepted, invalid, control p r receipt invalid⟩

theorem case_354_to_345_accepted_integrity_value_at_the_invalid_receipt : (
open CWE in ∀ {E M V : Type} (auth : DataAuthenticity (E × M × V)) e,
  (∀ m v, auth.verification.Applies (e,m,v) → auth.verification.site.check (e,m,v) = some true) →
  (∀ m v, auth.verification.site.check (e,m,v) = some true → auth.accepts (e,m,v)) →
  (∀ m v, auth.valid (e,m,v) → auth.verification.property (e,m,v)) →
  (∀ m v, ¬ auth.verification.property (e,m,v) → auth.rejectedWithAdequateVerification (e,m,v)) →
  ImproperIntegrityCheckValueValidation auth.verification e → ∃ m v, InsufficientVerificationOfDataAuthenticity auth (e,m,v)
) :=
by
  intro E M V auth e checked admission criterion control
  rintro ⟨m, v, required, wrong⟩
  have passed := checked m v required
  have invalid : ¬ auth.verification.property (e,m,v) :=
    fun holds => wrong ⟨true, passed, ⟨fun _ => holds, fun _ => rfl⟩⟩
  exact ⟨m, v, required, wrong, admission m v passed, fun valid => invalid (criterion m v valid), control m v invalid⟩

theorem case_924_to_345_a_modified_delivery_realized_at_the_receiver : (
open CWE in ∀ {E C P M A : Type} (channel : ChannelIntegrity E C P M A)
    (auth : DataAuthenticity (E × C × P × M × A)) e,
  (∀ c p m a, channel.established e c p → channel.received e c p m →
    channel.possible e c p m a → channel.admitted e c p m a → ¬ channel.unmodified e c p m a →
    auth.verification.Applies (e,c,p,m,a) ∧ auth.accepts (e,c,p,m,a)) →
  (∀ c p m a, auth.valid (e,c,p,m,a) → channel.unmodified e c p m a) →
  (∀ r, auth.verification.Correct r → auth.accepts r → auth.valid r) →
  (∀ c p m a, ¬ channel.unmodified e c p m a → auth.rejectedWithAdequateVerification (e,c,p,m,a)) →
  InsufficientChannelMessageIntegrity channel e → ∃ c p m a, channel.received e c p m ∧
    InsufficientVerificationOfDataAuthenticity auth (e,c,p,m,a)
) :=
by
  intro E C P M A channel auth e realized authentic enforces control
  rintro ⟨_, c, p, m, established, received, a, possible, admitted, changed⟩
  obtain ⟨required, accepted⟩ := realized c p m a established received possible admitted changed
  have invalid := fun valid => changed (authentic c p m a valid)
  exact ⟨c, p, m, a, received, required, fun correct => invalid (enforces _ correct accepted), accepted, invalid, control c p m a changed⟩

theorem case_924_modifiable_channel_with_an_unchanged_observed_sample : (
open CWE in
  let channel : ChannelIntegrity Unit Unit Unit Bool Bool :=
    ⟨fun _ => True, fun _ _ _ => True, fun _ _ _ m => m = false, fun _ _ _ _ _ => True,
      fun _ _ _ _ _ => True, fun _ _ _ m a => m = a⟩
  let unchanged := channel.unmodified () () () false
  let auth : DataAuthenticity Bool := ⟨⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => none⟩, unchanged⟩,
    unchanged, channel.received () () (), fun sample => ¬ unchanged sample⟩
  InsufficientChannelMessageIntegrity channel () ∧ auth.accepts false ∧ ¬ InsufficientVerificationOfDataAuthenticity auth false
) :=
open CWE in ⟨⟨trivial, (), (), false, trivial, rfl, true, trivial, trivial, by decide⟩, rfl, DataAuthenticity.valid_receipt rfl⟩

end VulnologyTests.Proofs.MessageIntegrity__DataAuthenticity
