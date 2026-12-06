import Vulnology.CWE.RaceCWE362
import Vulnology.CWE.SignalRaceCWE364
import Vulnology.CWE.RaceCWE367
import Vulnology.CWE.RaceCWE368
import Vulnology.Mod.SensitiveSignalHandler
import Vulnology.CWE.CWE663ConcurrentNonReentrantCall
import Vulnology.CWE.CWE1265UnintendedNestedInvocation

/-! Parent-relation transfers and separation boundaries for software concurrency
and synchronization weaknesses (CWE-364, 367, 368, 432, 663, 1265). -/
namespace CWE.SoftwareConcurrencyParents

open CWE

private theorem runs_append {State Event : Type} {step : State → Event → State → Prop}
    {s t u : State} {e₁ e₂ : List Event}
    (h₁ : TransitionSystem.Runs step s e₁ t) (h₂ : TransitionSystem.Runs step t e₂ u) :
    TransitionSystem.Runs step s (e₁ ++ e₂) u := by
  induction h₁ with
  | nil => exact h₂
  | cons move _ ih => exact .cons move (ih h₂)

private theorem runs_flips {State Event : Type} {step : State → Event → State → Prop}
    {P : State → Prop} {s t : State} {events : List Event}
    (run : TransitionSystem.Runs step s events t) (holds : P s) (fails : ¬ P t) :
    ∃ prefixEvents before event after,
      TransitionSystem.Runs step s prefixEvents before ∧
      step before event after ∧ P before ∧ ¬ P after := by
  induction run with
  | nil state => exact absurd holds fails
  | @cons s' t' u' e' _ move rest ih =>
    classical
    by_cases nextHolds : P t'
    · rcases ih nextHolds fails with ⟨pref, before, ev, after, runPref, stepEv, pBefore, notPAfter⟩
      exact ⟨e' :: pref, before, ev, after, .cons move runPref, stepEv, pBefore, notPAfter⟩
    · exact ⟨[], s', e', t', .nil s', move, holds, nextHolds⟩

private theorem history_prefix_after {State Event : Type} {step : State → Event → State → Prop}
    {initial final : State} {history : List (TransitionSystem.History.Move State Event)}
    (valid : TransitionSystem.History.Valid step initial history final) :
    ∀ {idx : Nat} {move : TransitionSystem.History.Move State Event},
      history[idx]? = some move →
      ∃ events, TransitionSystem.Runs step initial events move.after := by
  induction valid with
  | nil state =>
    intro idx move h
    simp at h
  | cons stepMove rest ih =>
    intro idx move h
    cases idx with
    | zero =>
      simp at h
      subst h
      exact ⟨[_], .cons stepMove (.nil _)⟩
    | succ k =>
      simp at h
      rcases ih h with ⟨events, run⟩
      exact ⟨_ :: events, .cons stepMove run⟩

/-! ### CWE-364 -> CWE-362 -/

theorem signalTimingRace_implies_concurrentExecutionRace
    {Machine Event Handler Signal Invocation Context Resource Assumption Actor : Type}
    {execution : SignalExecution Machine Event Handler Signal Invocation Context}
    {timing : SignalTimingContract execution Resource Assumption}
    {race : RaceWindow Machine Event Resource Actor} {initial : Machine}
    (sameStep : race.synchronization.step = execution.step)
    (child : SignalTimingRace execution timing initial)
    (bridge : ∀ active action after handler invocation interrupted resource assumption,
      execution.executing active handler invocation →
      execution.suspended active invocation interrupted →
      timing.sensitiveWork active interrupted resource assumption →
      timing.access active action after handler invocation resource →
      ¬ timing.permitted active action interrupted resource assumption →
      ∃ owner modifier,
        race.synchronization.inScope resource ∧
        race.synchronization.shared resource ∧
        race.synchronization.requiresExclusive resource ∧
        race.exclusiveWindow active resource owner ∧
        race.concurrent active action after resource owner modifier ∧
        owner ≠ modifier ∧
        race.eventActor action modifier ∧
        race.modifies active action after resource) :
    ConcurrentExecutionRace race initial := by
  rcases child with ⟨events, before, delivery, entered, between, active, action, after,
    handler, signal, invocation, interrupted, resource, assumption,
    runBefore, stepDeliv, _, _, _, runBetween, execAct, suspAct, sensWork, stepAct, acc, notPerm⟩
  rcases bridge active action after handler invocation interrupted resource assumption
    execAct suspAct sensWork acc notPerm with
    ⟨owner, modifier, hScope, hShared, hExcl, hWin, hConc, hNeq, hActor, hMod⟩
  have runToActive : TransitionSystem.Runs execution.step initial (events ++ delivery :: between) active :=
    runs_append runBefore (.cons stepDeliv runBetween)
  rw [← sameStep] at runToActive stepAct
  exact ⟨events ++ delivery :: between, active, action, after, resource, owner, modifier,
    runToActive, stepAct, hScope, hShared, hExcl, hWin, hConc, hNeq, hActor, hMod⟩

private abbrev unitRace : RaceWindow Unit Unit Unit Bool where
  synchronization := {
    step := fun _ _ _ => True
    inScope := fun _ => True
    shared := fun _ => True
    requiresExclusive := fun _ => True
    requiresCoordination := fun _ => True
    overlaps := fun _ _ a b => a = false ∧ b = true
    used := fun _ _ _ => True
    attempted := fun _ _ _ => False
    coordinated := fun _ _ => False
  }
  exclusiveWindow := fun _ _ a => a = false
  concurrent := fun _ _ _ _ a b => a = false ∧ b = true
  eventActor := fun _ b => b = true
  modifies := fun _ _ _ _ => True

private abbrev noSignalExec : SignalExecution Unit Unit Unit Unit Unit Unit where
  step := fun _ _ _ => True
  inScope := fun _ => True
  defined := fun _ => True
  delivers := fun _ _ _ _ _ _ _ => False
  executing := fun _ _ _ => False
  suspended := fun _ _ _ => False

private abbrev emptyTiming : SignalTimingContract noSignalExec Unit Unit where
  sensitiveWork := fun _ _ _ _ => False
  access := fun _ _ _ _ _ _ => False
  permitted := fun _ _ _ _ _ => True

private abbrev emptyReturn : SignalReturnContract noSignalExec where
  required := fun _ => False
  allowed := fun _ _ => True
  transfers := fun _ _ _ _ _ _ => False

private abbrev emptyCard : SignalCardinalityContract noSignalExec Unit Unit where
  requiresAtMostOnce := fun _ _ _ => False
  invocationScope := fun _ _ _ _ _ _ => False
  performs := fun _ _ _ _ _ _ _ => False

theorem race_without_signal_boundary :
    ConcurrentExecutionRace unitRace () ∧
      ¬ SignalHandlerRace noSignalExec emptyTiming emptyReturn emptyCard () :=
  ⟨⟨[], (), (), (), (), false, true, .nil (), trivial, trivial, trivial, trivial,
      rfl, ⟨rfl, rfl⟩, by decide, rfl, trivial⟩,
    no_signal_deliveries_excludes_race (fun _ _ _ _ _ _ _ h => h)⟩

/-! ### CWE-367 -> CWE-362 -/

theorem toctou_implies_concurrentExecutionRace
    {Machine Event Resource Ticket Actor : Type}
    {p : CheckedResourceUse Machine Event Resource Ticket}
    {race : RaceWindow Machine Event Resource Actor} {initial : Machine}
    (sameStep : race.synchronization.step = p.step)
    (child : TimeOfCheckUseRace p initial)
    (bridge : ∀ checked before event after resource ticket,
      p.inScope resource →
      p.conclusionHolds checked resource ticket →
      p.conclusionHolds before resource ticket →
      ¬ p.conclusionHolds after resource ticket →
      p.step before event after →
      ∃ owner modifier,
        race.synchronization.inScope resource ∧
        race.synchronization.shared resource ∧
        race.synchronization.requiresExclusive resource ∧
        race.exclusiveWindow before resource owner ∧
        race.concurrent before event after resource owner modifier ∧
        owner ≠ modifier ∧
        race.eventActor event modifier ∧
        race.modifies before event after resource) :
    ConcurrentExecutionRace race initial := by
  rcases child with ⟨events, before, check, checked, between, beforeUse, use, after,
    resource, ticket, runBefore, stepCheck, hScope, _, holdsChecked, runBetween,
    notHoldsBeforeUse, _, _⟩
  rcases runs_flips (P := fun s => p.conclusionHolds s resource ticket)
    runBetween holdsChecked notHoldsBeforeUse with
    ⟨pref, midBefore, midEvent, midAfter, runPref, stepMid, holdsMid, notHoldsMid⟩
  rcases bridge checked midBefore midEvent midAfter resource ticket
    hScope holdsChecked holdsMid notHoldsMid stepMid with
    ⟨owner, modifier, rScope, rShared, rExcl, rWin, rConc, rNeq, rActor, rMod⟩
  have runToMid : TransitionSystem.Runs p.step initial (events ++ check :: pref) midBefore :=
    runs_append runBefore (.cons stepCheck runPref)
  rw [← sameStep] at runToMid stepMid
  exact ⟨events ++ check :: pref, midBefore, midEvent, midAfter, resource, owner, modifier,
    runToMid, stepMid, rScope, rShared, rExcl, rWin, rConc, rNeq, rActor, rMod⟩

private abbrev noCheckUse : CheckedResourceUse Unit Unit Unit Unit where
  step := fun _ _ _ => True
  inScope := fun _ => True
  checks := fun _ _ _ _ _ => False
  conclusionHolds := fun _ _ _ => True
  reliesOn := fun _ _ _ _ _ => False

theorem race_without_toctou_boundary :
    ConcurrentExecutionRace unitRace () ∧ ¬ TimeOfCheckUseRace noCheckUse () := by
  refine ⟨race_without_signal_boundary.1, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, noCheck, _⟩
  exact noCheck

/-! ### CWE-368 -> CWE-362 -/

theorem contextSwitchRace_implies_concurrentExecutionRace
    {Machine Event Switch Context Resource Actor : Type}
    {p : SecurityContextSwitch Machine Event Switch Context}
    {race : RaceWindow Machine Event Resource Actor} {initial : Machine}
    (sameStep : race.synchronization.step = p.step)
    (child : ContextSwitchRace p initial)
    (bridge : ∀ exposed attack after occurrence source target,
      p.inScope occurrence → p.crossesBoundary source target →
      p.pending exposed occurrence source target →
      p.attackerEffect exposed attack after occurrence source target →
      ∃ resource owner modifier,
        race.synchronization.inScope resource ∧
        race.synchronization.shared resource ∧
        race.synchronization.requiresExclusive resource ∧
        race.exclusiveWindow exposed resource owner ∧
        race.concurrent exposed attack after resource owner modifier ∧
        owner ≠ modifier ∧
        race.eventActor attack modifier ∧
        race.modifies exposed attack after resource) :
    ConcurrentExecutionRace race initial := by
  rcases child with ⟨events, before, beginEvent, started, between, exposed, attack, after,
    occurrence, source, target, runBefore, stepBegin, hScope, hCross, _, _, runBetween,
    hPending, stepAttack, hEffect⟩
  rcases bridge exposed attack after occurrence source target hScope hCross hPending hEffect with
    ⟨resource, owner, modifier, rScope, rShared, rExcl, rWin, rConc, rNeq, rActor, rMod⟩
  have runToExposed : TransitionSystem.Runs p.step initial (events ++ beginEvent :: between) exposed :=
    runs_append runBefore (.cons stepBegin runBetween)
  rw [← sameStep] at runToExposed stepAttack
  exact ⟨events ++ beginEvent :: between, exposed, attack, after, resource, owner, modifier,
    runToExposed, stepAttack, rScope, rShared, rExcl, rWin, rConc, rNeq, rActor, rMod⟩

private abbrev noSwitch : SecurityContextSwitch Unit Unit Unit Unit where
  step := fun _ _ _ => True
  inScope := fun _ => True
  crossesBoundary := fun _ _ => False
  beginSwitch := fun _ _ _ _ _ _ => False
  pending := fun _ _ _ _ => False
  attackerEffect := fun _ _ _ _ _ _ => False

theorem race_without_contextSwitch_boundary :
    ConcurrentExecutionRace unitRace () ∧ ¬ ContextSwitchRace noSwitch () := by
  refine ⟨race_without_signal_boundary.1, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, noCross, _⟩
  exact noCross

/-! ### CWE-432 -> CWE-364 -/

theorem dangerousSignalHandler_implies_signalHandlerRace
    {Machine Event Handler Signal Invocation Context Resource Scope Assumption Effect : Type}
    {execution : SignalExecution Machine Event Handler Signal Invocation Context}
    {exclusion : SignalHandlerExclusion execution Resource Scope}
    {timing : SignalTimingContract execution Resource Assumption}
    {control : SignalReturnContract execution}
    {cardinality : SignalCardinalityContract execution Scope Effect}
    {initial : Machine}
    (child : DangerousSignalHandlerNotDisabled execution exclusion initial)
    (bridge : ∀ active incomingDelivery after original incoming originalInvocation
        incomingInvocation incomingInterrupted resource scope,
      exclusion.running active original originalInvocation →
      exclusion.sharedState original incoming resource scope →
      exclusion.requiresPrevention active original originalInvocation incoming resource scope →
      exclusion.entryWhileSensitive active incomingDelivery after original originalInvocation
        incoming incomingInvocation resource scope →
      ∃ between action final assumption,
        TransitionSystem.Runs execution.step after between final ∧
        execution.executing final incoming incomingInvocation ∧
        execution.suspended final incomingInvocation incomingInterrupted ∧
        timing.sensitiveWork final incomingInterrupted resource assumption ∧
        ∃ afterAction,
          execution.step final action afterAction ∧
          timing.access final action afterAction incoming incomingInvocation resource ∧
          ¬ timing.permitted final action incomingInterrupted resource assumption) :
    SignalHandlerRace execution timing control cardinality initial := by
  rcases child with ⟨events, before, origDeliv, started, between, active, incDeliv, after,
    original, incoming, origSig, incSig, origInv, incInv, origInt, incInt, resource, scope,
    runBefore, stepOrig, _, _, _, runBetween, hRunning, _, hShared, hReqPrev,
    hIncScope, hIncDef, _, stepInc, hDelivInc, hEntrySens⟩
  rcases bridge active incDeliv after original incoming origInv incInv incInt resource scope
    hRunning hShared hReqPrev hEntrySens with
    ⟨between2, action, final, assumption, runBetween2, hExec, hSusp, hSens, afterAction,
      stepAct, hAcc, hNotPerm⟩
  have runToActive : TransitionSystem.Runs execution.step initial (events ++ origDeliv :: between) active :=
    runs_append runBefore (.cons stepOrig runBetween)
  exact Or.inl ⟨events ++ origDeliv :: between, active, incDeliv, after, between2, final,
    action, afterAction, incoming, incSig, incInv, incInt, resource, assumption,
    runToActive, stepInc, hIncScope, hIncDef, hDelivInc, runBetween2, hExec, hSusp,
    hSens, stepAct, hAcc, hNotPerm⟩

private abbrev unitSignalExec : SignalExecution Unit Unit Unit Unit Unit Unit where
  step := fun _ _ _ => True
  inScope := fun _ => True
  defined := fun _ => True
  delivers := fun _ _ _ _ _ _ _ => True
  executing := fun _ _ _ => True
  suspended := fun _ _ _ => True

private abbrev unitTiming : SignalTimingContract unitSignalExec Unit Unit where
  sensitiveWork := fun _ _ _ _ => True
  access := fun _ _ _ _ _ _ => True
  permitted := fun _ _ _ _ _ => False

private abbrev unitReturn : SignalReturnContract unitSignalExec where
  required := fun _ => False
  allowed := fun _ _ => True
  transfers := fun _ _ _ _ _ _ => False

private abbrev unitCard : SignalCardinalityContract unitSignalExec Unit Unit where
  requiresAtMostOnce := fun _ _ _ => False
  invocationScope := fun _ _ _ _ _ _ => False
  performs := fun _ _ _ _ _ _ _ => False

private abbrev noExclusion : SignalHandlerExclusion unitSignalExec Unit Unit where
  inScope := fun _ _ => True
  running := fun _ _ _ => False
  sharedState := fun _ _ _ _ => False
  requiresPrevention := fun _ _ _ _ _ _ => False
  entryWhileSensitive := fun _ _ _ _ _ _ _ _ _ => False

theorem signalRace_without_nestedHandler_boundary :
    SignalHandlerRace unitSignalExec unitTiming unitReturn unitCard () ∧
      ¬ DangerousSignalHandlerNotDisabled unitSignalExec noExclusion () := by
  refine ⟨Or.inl ⟨[], (), (), (), [], (), (), (), (), (), (), (), (), (),
      .nil (), trivial, trivial, trivial, trivial, .nil (), trivial, trivial, trivial,
      trivial, trivial, fun h => h⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, notRunning, _⟩
  exact notRunning

/-! ### CWE-663 -> CWE-662 -/

theorem concurrentNonReentrantCall_implies_improperSynchronization
    {Machine Event Frame Function Resource Actor : Type}
    {p : ConcurrentInvocation Machine Event Frame Function Resource}
    {sync : SynchronizationProtocol Machine Event Resource Actor} {initial : Machine}
    (sameStep : sync.step = p.step)
    (child : ConcurrentNonReentrantCall p initial)
    (bridge : ∀ (opportunity : TransitionSystem.History.Move Machine Event)
        original competitor function resource,
      p.nonReentrantFunction function →
      p.active opportunity.before original →
      p.competing opportunity.before original competitor →
      ((∃ nested, p.invokes opportunity.before opportunity.event opportunity.after
          competitor nested function resource) ∨
        p.influences opportunity.before opportunity.event opportunity.after competitor resource) →
      sync.inScope resource ∧ sync.shared resource ∧ sync.requiresExclusive resource ∧
      ∃ first second, sync.overlaps opportunity.after resource first second ∧ first ≠ second) :
    ImproperSynchronization sync initial := by
  rcases child with ⟨history, final, i, j, call, opportunity, caller, original, competitor,
    function, resource, hValid, _, hAtJ, _, _, hNonReent, hActive, hComp, hOverlap⟩
  rcases history_prefix_after hValid hAtJ with ⟨events, runToAfter⟩
  rcases bridge opportunity original competitor function resource hNonReent hActive hComp hOverlap with
    ⟨hScope, hShared, hExcl, first, second, hOver, hNeq⟩
  rw [← sameStep] at runToAfter
  refine ⟨events, opportunity.after, runToAfter, ?_⟩
  intro safe
  exact hNeq (safe resource hScope hShared hExcl first second hOver)

private abbrev noNonReentrant : ConcurrentInvocation Unit Unit Unit Unit Unit where
  step := fun _ _ _ => True
  active := fun _ _ => True
  invokes := fun _ _ _ _ _ _ _ => True
  nonReentrantFunction := fun _ => False
  competing := fun _ _ _ => True
  influences := fun _ _ _ _ _ => True

theorem sync_without_nonReentrantCall_boundary :
    ImproperSynchronization unitRace.synchronization () ∧
      ¬ ConcurrentNonReentrantCall noNonReentrant () := by
  refine ⟨⟨[], (), .nil (), fun safe => Bool.false_ne_true (safe () trivial trivial trivial false true ⟨rfl, rfl⟩)⟩, ?_⟩
  exact no_non_reentrant_calls_excludes_concurrent_call (fun _ _ _ _ _ _ _ _ h => h)

/-! ### CWE-1265 -> CWE-662 -/

theorem unintendedNestedInvocation_implies_improperSynchronization
    {Machine Event Frame Function Resource Value Actor : Type}
    {p : NestedInvocation Machine Event Frame Function Resource Value}
    {sync : SynchronizationProtocol Machine Event Resource Actor} {initial : Machine}
    (sameStep : sync.step = p.step)
    (child : UnintendedNestedNonReentrantInvocation p initial)
    (bridge : ∀ (nested effect : TransitionSystem.History.Move Machine Event)
        entryFrame parent nestedFrame nestedFunction resource,
      p.active nested.before entryFrame →
      p.within nested.before entryFrame parent →
      p.invokes nested.before nested.event nested.after parent nestedFrame nestedFunction resource →
      p.nonReentrantFunction nestedFunction →
      p.active effect.before entryFrame →
      p.active effect.after entryFrame →
      sync.inScope resource ∧ sync.shared resource ∧ sync.requiresExclusive resource ∧
      ∃ first second, sync.overlaps effect.after resource first second ∧ first ≠ second) :
    ImproperSynchronization sync initial := by
  rcases child with ⟨history, final, i, j, k, entry, nested, effect,
    caller, entryFrame, parent, nestedFrame, effectFrame, entryFunction, nestedFunction,
    entryResource, resource, hValid, _, _, hAtK, _, _, _, _, _, _, hActEntry, hWithin,
    hInvNested, hNonReent, _, _, hEffBefore, hEffAfter, _⟩
  rcases history_prefix_after hValid hAtK with ⟨events, runToAfter⟩
  rcases bridge nested effect entryFrame parent nestedFrame nestedFunction resource
    hActEntry hWithin hInvNested hNonReent hEffBefore hEffAfter with
    ⟨hScope, hShared, hExcl, first, second, hOver, hNeq⟩
  rw [← sameStep] at runToAfter
  refine ⟨events, effect.after, runToAfter, ?_⟩
  intro safe
  exact hNeq (safe resource hScope hShared hExcl first second hOver)

private abbrev noNestedBelief : NestedInvocation Unit Unit Unit Unit Unit Unit where
  step := fun _ _ _ => True
  active := fun _ _ => True
  invokes := fun _ _ _ _ _ _ _ => True
  nonReentrantFunction := fun _ => True
  within := fun _ _ _ => True
  believedReentrant := fun _ _ => False
  expectsUnchanged := fun _ _ _ _ => True
  value := fun _ _ => ()
  effectBy := fun _ _ _ _ _ => True

theorem sync_without_nestedInvocation_boundary :
    ImproperSynchronization unitRace.synchronization () ∧
      ¬ UnintendedNestedNonReentrantInvocation noNestedBelief () := by
  refine ⟨sync_without_nonReentrantCall_boundary.1, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, noBelief, _⟩
  exact noBelief

end CWE.SoftwareConcurrencyParents
