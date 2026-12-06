import Vulnology.CWE.FunctionChannelEndpoints

namespace VulnologyTests.Proofs.FunctionChannelEndpoints

theorem case_419_primary_unintended_peer : (
open CWE in ∀ {Ch Op T K O Peer : Type} (m : FunctionChannels Ch Op T K) (e : EndpointRestriction O Ch Peer) {o p f}, UnprotectedPrimaryChannel m p f → (m.primary p f → e.established o p) → (m.administration f ∨ m.restricted f → e.protectedOperation o p) → (∀ t, ProtectionMechanismFailure m.defense (p,f) t → ∃ x, e.admits o p x ∧ ¬ e.intended o p x) → ImproperRestrictionOfChannelToIntendedEndpoints e o
) :=
by intro Ch Op T K O Peer m e o p f w used protectedOp peer; exact CWE.FunctionChannels.primary_peer m e w used protectedOp peer

theorem case_420_alternate_unintended_peer : (
open CWE in ∀ {Ch Op T K O Peer : Type} (m : FunctionChannels Ch Op T K) (e : EndpointRestriction O Ch Peer) {o p a f}, UnprotectedAlternateChannel m p a f → (m.alternate a f → e.established o a) → e.protectedOperation o a → (∀ t, m.level f t → m.defense.Covered (p,f) t → ¬ m.defense.Covered (a,f) t → ∃ x, e.admits o a x ∧ ¬ e.intended o a x) → ImproperRestrictionOfChannelToIntendedEndpoints e o
) :=
by intro Ch Op T K O Peer m e o p a f w used sensitive peer; exact CWE.FunctionChannels.alternate_peer m e w used sensitive peer

theorem case_419_420_contained_peers : (
open CWE in ∃ (m : FunctionChannels Bool Unit Bool Bool) (e : EndpointRestriction Unit Bool Unit), UnprotectedPrimaryChannel m false () ∧ UnprotectedAlternateChannel m false true () ∧ ¬ ImproperRestrictionOfChannelToIntendedEndpoints e ()
) :=
CWE.FunctionChannels.contained_despite_both

end VulnologyTests.Proofs.FunctionChannelEndpoints
