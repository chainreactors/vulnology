import Vulnology.CWE.SoftwareConcurrencyParents

namespace VulnologyTests.Proofs.SoftwareConcurrencyParents

theorem case_364_to_362_transfer : (
open CWE CWE.SoftwareConcurrencyParents in ∀ {Machine Event Handler Signal Invocation Context Resource Assumption Actor : Type} {execution : SignalExecution Machine Event Handler Signal Invocation Context} {timing : SignalTimingContract execution Resource Assumption} {race : RaceWindow Machine Event Resource Actor} {initial : Machine} (sameStep : race.synchronization.step = execution.step) (child : SignalTimingRace execution timing initial) (bridge : ∀ active action after handler invocation interrupted resource assumption, execution.executing active handler invocation → execution.suspended active invocation interrupted → timing.sensitiveWork active interrupted resource assumption → timing.access active action after handler invocation resource → ¬ timing.permitted active action interrupted resource assumption → ∃ owner modifier, race.synchronization.inScope resource ∧ race.synchronization.shared resource ∧ race.synchronization.requiresExclusive resource ∧ race.exclusiveWindow active resource owner ∧ race.concurrent active action after resource owner modifier ∧ owner ≠ modifier ∧ race.eventActor action modifier ∧ race.modifies active action after resource), ConcurrentExecutionRace race initial
) :=
@CWE.SoftwareConcurrencyParents.signalTimingRace_implies_concurrentExecutionRace

theorem case_364_to_362_boundary : (
open CWE CWE.SoftwareConcurrencyParents in ConcurrentExecutionRace unitRace () ∧ ¬ SignalHandlerRace noSignalExec emptyTiming emptyReturn emptyCard ()
) :=
CWE.SoftwareConcurrencyParents.race_without_signal_boundary

theorem case_367_to_362_transfer : (
open CWE CWE.SoftwareConcurrencyParents in ∀ {Machine Event Resource Ticket Actor : Type} {p : CheckedResourceUse Machine Event Resource Ticket} {race : RaceWindow Machine Event Resource Actor} {initial : Machine} (sameStep : race.synchronization.step = p.step) (child : TimeOfCheckUseRace p initial) (bridge : ∀ checked before event after resource ticket, p.inScope resource → p.conclusionHolds checked resource ticket → p.conclusionHolds before resource ticket → ¬ p.conclusionHolds after resource ticket → p.step before event after → ∃ owner modifier, race.synchronization.inScope resource ∧ race.synchronization.shared resource ∧ race.synchronization.requiresExclusive resource ∧ race.exclusiveWindow before resource owner ∧ race.concurrent before event after resource owner modifier ∧ owner ≠ modifier ∧ race.eventActor event modifier ∧ race.modifies before event after resource), ConcurrentExecutionRace race initial
) :=
@CWE.SoftwareConcurrencyParents.toctou_implies_concurrentExecutionRace

theorem case_367_to_362_boundary : (
open CWE CWE.SoftwareConcurrencyParents in ConcurrentExecutionRace unitRace () ∧ ¬ TimeOfCheckUseRace noCheckUse ()
) :=
CWE.SoftwareConcurrencyParents.race_without_toctou_boundary

theorem case_368_to_362_transfer : (
open CWE CWE.SoftwareConcurrencyParents in ∀ {Machine Event Switch Context Resource Actor : Type} {p : SecurityContextSwitch Machine Event Switch Context} {race : RaceWindow Machine Event Resource Actor} {initial : Machine} (sameStep : race.synchronization.step = p.step) (child : ContextSwitchRace p initial) (bridge : ∀ exposed attack after occurrence source target, p.inScope occurrence → p.crossesBoundary source target → p.pending exposed occurrence source target → p.attackerEffect exposed attack after occurrence source target → ∃ resource owner modifier, race.synchronization.inScope resource ∧ race.synchronization.shared resource ∧ race.synchronization.requiresExclusive resource ∧ race.exclusiveWindow exposed resource owner ∧ race.concurrent exposed attack after resource owner modifier ∧ owner ≠ modifier ∧ race.eventActor attack modifier ∧ race.modifies exposed attack after resource), ConcurrentExecutionRace race initial
) :=
@CWE.SoftwareConcurrencyParents.contextSwitchRace_implies_concurrentExecutionRace

theorem case_368_to_362_boundary : (
open CWE CWE.SoftwareConcurrencyParents in ConcurrentExecutionRace unitRace () ∧ ¬ ContextSwitchRace noSwitch ()
) :=
CWE.SoftwareConcurrencyParents.race_without_contextSwitch_boundary

theorem case_432_to_364_transfer : (
open CWE CWE.SoftwareConcurrencyParents in ∀ {Machine Event Handler Signal Invocation Context Resource Scope Assumption Effect : Type} {execution : SignalExecution Machine Event Handler Signal Invocation Context} {exclusion : SignalHandlerExclusion execution Resource Scope} {timing : SignalTimingContract execution Resource Assumption} {control : SignalReturnContract execution} {cardinality : SignalCardinalityContract execution Scope Effect} {initial : Machine} (child : DangerousSignalHandlerNotDisabled execution exclusion initial) (bridge : ∀ active incomingDelivery after original incoming originalInvocation incomingInvocation incomingInterrupted resource scope, exclusion.running active original originalInvocation → exclusion.sharedState original incoming resource scope → exclusion.requiresPrevention active original originalInvocation incoming resource scope → exclusion.entryWhileSensitive active incomingDelivery after original originalInvocation incoming incomingInvocation resource scope → ∃ between action final assumption, TransitionSystem.Runs execution.step after between final ∧ execution.executing final incoming incomingInvocation ∧ execution.suspended final incomingInvocation incomingInterrupted ∧ timing.sensitiveWork final incomingInterrupted resource assumption ∧ ∃ afterAction, execution.step final action afterAction ∧ timing.access final action afterAction incoming incomingInvocation resource ∧ ¬ timing.permitted final action incomingInterrupted resource assumption), SignalHandlerRace execution timing control cardinality initial
) :=
@CWE.SoftwareConcurrencyParents.dangerousSignalHandler_implies_signalHandlerRace

theorem case_432_to_364_boundary : (
open CWE CWE.SoftwareConcurrencyParents in SignalHandlerRace unitSignalExec unitTiming unitReturn unitCard () ∧ ¬ DangerousSignalHandlerNotDisabled unitSignalExec noExclusion ()
) :=
CWE.SoftwareConcurrencyParents.signalRace_without_nestedHandler_boundary

theorem case_663_to_662_transfer : (
open CWE CWE.SoftwareConcurrencyParents in ∀ {Machine Event Frame Function Resource Actor : Type} {p : ConcurrentInvocation Machine Event Frame Function Resource} {sync : SynchronizationProtocol Machine Event Resource Actor} {initial : Machine} (sameStep : sync.step = p.step) (child : ConcurrentNonReentrantCall p initial) (bridge : ∀ (opportunity : TransitionSystem.History.Move Machine Event) original competitor function resource, p.nonReentrantFunction function → p.active opportunity.before original → p.competing opportunity.before original competitor → ((∃ nested, p.invokes opportunity.before opportunity.event opportunity.after competitor nested function resource) ∨ p.influences opportunity.before opportunity.event opportunity.after competitor resource) → sync.inScope resource ∧ sync.shared resource ∧ sync.requiresExclusive resource ∧ ∃ first second, sync.overlaps opportunity.after resource first second ∧ first ≠ second), ImproperSynchronization sync initial
) :=
@CWE.SoftwareConcurrencyParents.concurrentNonReentrantCall_implies_improperSynchronization

theorem case_663_to_662_boundary : (
open CWE CWE.SoftwareConcurrencyParents in ImproperSynchronization unitRace.synchronization () ∧ ¬ ConcurrentNonReentrantCall noNonReentrant ()
) :=
CWE.SoftwareConcurrencyParents.sync_without_nonReentrantCall_boundary

theorem case_1265_to_662_transfer : (
open CWE CWE.SoftwareConcurrencyParents in ∀ {Machine Event Frame Function Resource Value Actor : Type} {p : NestedInvocation Machine Event Frame Function Resource Value} {sync : SynchronizationProtocol Machine Event Resource Actor} {initial : Machine} (sameStep : sync.step = p.step) (child : UnintendedNestedNonReentrantInvocation p initial) (bridge : ∀ (nested effect : TransitionSystem.History.Move Machine Event) entryFrame parent nestedFrame nestedFunction resource, p.active nested.before entryFrame → p.within nested.before entryFrame parent → p.invokes nested.before nested.event nested.after parent nestedFrame nestedFunction resource → p.nonReentrantFunction nestedFunction → p.active effect.before entryFrame → p.active effect.after entryFrame → sync.inScope resource ∧ sync.shared resource ∧ sync.requiresExclusive resource ∧ ∃ first second, sync.overlaps effect.after resource first second ∧ first ≠ second), ImproperSynchronization sync initial
) :=
@CWE.SoftwareConcurrencyParents.unintendedNestedInvocation_implies_improperSynchronization

theorem case_1265_to_662_boundary : (
open CWE CWE.SoftwareConcurrencyParents in ImproperSynchronization unitRace.synchronization () ∧ ¬ UnintendedNestedNonReentrantInvocation noNestedBelief ()
) :=
CWE.SoftwareConcurrencyParents.sync_without_nestedInvocation_boundary

end VulnologyTests.Proofs.SoftwareConcurrencyParents
