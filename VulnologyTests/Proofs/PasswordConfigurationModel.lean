import Vulnology.Mod.PasswordConfigurationModel

namespace VulnologyTests.Proofs.PasswordConfigurationModel

theorem case_258_to_260_potential_reader_of_configured_value : (
open CWE in ∀ {O I C R H A : Type} (m : PasswordConfiguration O I C R H) (bytes : PasswordByteValues I)
    (x : PasswordConfigurationExposure O I R A) (o : O),
  (∀ carrier resource, m.ConfiguredAt o carrier resource → bytes.bytes (m.passwords.handling.information o) = [] →
    ∃ actor, x.mightRead o actor resource ∧ ¬ x.knowsBefore o actor (m.passwords.handling.information o)) →
  EmptyPasswordInConfigurationFile m bytes o → PasswordInConfigurationFile m x o
) :=
open CWE in fun m bytes x o potential ⟨carrier, resource, configured, empty⟩ => by
  obtain ⟨actor, readable, unknown⟩ := potential carrier resource configured empty
  exact ⟨carrier, resource, actor, configured, readable, unknown⟩

theorem case_260_known_to_every_potential_reader : (
open CWE in ∀ {O I C R H A : Type} {m : PasswordConfiguration O I C R H}
    {x : PasswordConfigurationExposure O I R A} {o : O},
  (∀ carrier resource actor, m.ConfiguredAt o carrier resource → x.mightRead o actor resource →
    x.knowsBefore o actor (m.passwords.handling.information o)) → ¬ PasswordInConfigurationFile m x o
) :=
@CWE.knownToEveryPotentialReader_excludes_passwordInConfiguration

end VulnologyTests.Proofs.PasswordConfigurationModel
