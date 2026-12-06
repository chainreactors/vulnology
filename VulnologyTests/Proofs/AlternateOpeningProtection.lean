import Vulnology.CWE.AlternateOpeningProtection

namespace VulnologyTests.Proofs.AlternateOpeningProtection

theorem case_421_to_420 : (
open CWE CWE.ChannelOpening in ∀ {Ch Op A T K : Type} {s : ChannelOpening Ch Op A} {m : FunctionChannels Ch Op T K} {p c : Ch} {f : Op}, RaceConditionDuringAccessToAlternateChannel s c f → p ≠ c → m.primary p f → (s.alternate c f → m.alternate c f) → m.requirement f = ChannelLevel.retainEach T → (∀ who, s.accessible c f who → ¬ s.authorized c f who → ∃ t, m.guarantees p f t ∧ ¬ m.guarantees c f t) → UnprotectedAlternateChannel m p c f
) :=
by intro Ch Op A T K s m p c f bad distinct primary role mode loss; exact CWE.ChannelOpening.to_alternate bad distinct primary role mode loss

theorem case_421_matched_level : (
open CWE CWE.ChannelOpening in RaceConditionDuringAccessToAlternateChannel Examples.exposed true () ∧ ¬ UnprotectedAlternateChannel Examples.equalControls.model false true ()
) :=
⟨CWE.ChannelOpening.Examples.exposed_other,CWE.ChannelOpening.Examples.same_level⟩

end VulnologyTests.Proofs.AlternateOpeningProtection
