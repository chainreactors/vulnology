import Vulnology.CWE.AlternateOpening

namespace VulnologyTests.Proofs.AlternateOpening

theorem case_421_notice_iff : (
open CWE CWE.ChannelOpening in ∀ (alt opened : Bool) (recipient : String) (authorized holders : List String), RaceConditionDuringAccessToAlternateChannel (notice alt opened recipient authorized holders) () () ↔ alt = true ∧ opened = true ∧ recipient ∈ authorized ∧ ∃ who ∈ holders, who ∉ authorized
) :=
CWE.ChannelOpening.notice_iff

end VulnologyTests.Proofs.AlternateOpening
