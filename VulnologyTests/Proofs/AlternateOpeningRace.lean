import Vulnology.CWE.AlternateOpeningRace

namespace VulnologyTests.Proofs.AlternateOpeningRace

theorem case_421_to_362 : (
open CWE CWE.ChannelOpening in ∀ {Ch Op A M E : Type} {s : ChannelOpening Ch Op A} {p : RaceWindow M E Ch A} {initial : M} {c : Ch} {f : Op}, RaceConditionDuringAccessToAlternateChannel s c f → p.synchronization.inScope c → p.synchronization.shared c → p.synchronization.requiresExclusive c → (∀ owner, s.openedFor c f owner → s.authorized c f owner → ∃ events before, TransitionSystem.Runs p.synchronization.step initial events before ∧ p.exclusiveWindow before c owner ∧ ∀ other, s.accessible c f other → ¬ s.authorized c f other → ∃ event after, p.synchronization.step before event after ∧ p.concurrent before event after c owner other ∧ p.eventActor event other ∧ p.modifies before event after c) → ConcurrentExecutionRace p initial
) :=
by intro Ch Op A M E s p initial c f bad scope shared required window; exact CWE.ChannelOpening.to_race bad scope shared required window

end VulnologyTests.Proofs.AlternateOpeningRace
