import Vulnology.CWE.ChannelNonendpoint

namespace VulnologyTests.Proofs.ChannelNonendpoint

theorem case_300_client_identity : (
open CWE CWE.ChannelBoundary in ChannelAccessibleByNonEndpoint (scenario (.identity .first) .access) ()
) :=
CWE.ChannelBoundary.gap_allows _ _

theorem case_300_server_identity : (
open CWE CWE.ChannelBoundary in ChannelAccessibleByNonEndpoint (scenario (.identity .second) .influence) ()
) :=
CWE.ChannelBoundary.gap_allows _ _

theorem case_300_channel_integrity : (
open CWE CWE.ChannelBoundary in ChannelAccessibleByNonEndpoint (scenario .integrity .influence) ()
) :=
CWE.ChannelBoundary.gap_allows _ _

theorem case_300_defended_duties : (
open CWE CWE.ChannelBoundary in ∀ {O C A K : Type} {m : Model O C A K} {o : O}, (∀ c, m.established o c → ∀ duty, m.defenses.Covered (o,c) duty) → ¬ ChannelAccessibleByNonEndpoint m o
) :=
CWE.ChannelBoundary.defended

theorem case_300_no_outside_capability : (
open CWE CWE.ChannelBoundary in ∀ {O C A K : Type} {m : Model O C A K} {o : O}, (∀ c, m.established o c → ∀ a, m.outside o c a → ∀ cap, ¬ m.capable o c a cap) → ¬ ChannelAccessibleByNonEndpoint m o
) :=
CWE.ChannelBoundary.no_capability

theorem case_300_independent_capability : (
open CWE CWE.ChannelBoundary in ∀ {O C A K : Type} {m : Model O C A K} {o : O}, (∀ c a d cap, m.outside o c a → m.capable o c a cap → ¬ m.enabledBy o c d a cap) → ¬ ChannelAccessibleByNonEndpoint m o
) :=
CWE.ChannelBoundary.independent_capability

theorem case_300_equal_public_sample : (
open CWE CWE.ChannelBoundary in ∀ label : String, ∃ r : Delivery, r.sent = label ∧ r.matches guarded ∧ r.matches (scenario .integrity .influence) ∧ ¬ ChannelAccessibleByNonEndpoint guarded () ∧ ChannelAccessibleByNonEndpoint (scenario .integrity .influence) ()
) :=
CWE.ChannelBoundary.same_delivery

theorem case_300_to_923 : (
open CWE CWE.ChannelBoundary in ∀ {O C A K : Type} {m : Model O C A K} {o : O}, ∀ p : EndpointRestriction O C A, ChannelAccessibleByNonEndpoint m o → (∀ c, m.established o c → p.established o c ∧ p.protectedOperation o c) → (∀ c a d cap, m.capable o c a cap → m.enabledBy o c d a cap → p.admits o c a) → (∀ c a, m.outside o c a → ¬ p.intended o c a) → ImproperRestrictionOfChannelToIntendedEndpoints p o
) :=
CWE.ChannelBoundary.to_923

theorem case_300_without_peer_admission : (
open CWE CWE.ChannelBoundary in ChannelAccessibleByNonEndpoint (scenario .integrity .influence) () ∧ ¬ ImproperRestrictionOfChannelToIntendedEndpoints restricted ()
) :=
CWE.ChannelBoundary.without_peer_admission

end VulnologyTests.Proofs.ChannelNonendpoint
