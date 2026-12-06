import Vulnology.Core.Verify
import Vulnology.CWE.RaceCWE362
import Vulnology.CWE.RaceCWE367

namespace Vulnology.Adapters.Concurrency

open CWE Vulnology.Core

/-! ### CWE-362: Concurrent Execution using Shared Resource with Improper Synchronization
    Explicit interleaved `TransitionSystem` trace witness -> proves `ConcurrentExecutionRace`
    and lifts directly to CWE-662 (`ImproperSynchronization`, which is `TransitionSystem.Vulnerable`). -/

inductive RaceAction where
  | enterExclusive (actor : Nat)
  | exitExclusive (actor : Nat)
  | modify (actor : Nat)
  deriving DecidableEq, Repr

structure RaceState where
  windowOwner : Option Nat
  overlapActors : Option (Nat × Nat)
  deriving DecidableEq, Repr

def RaceState.init : RaceState := ⟨none, none⟩

def raceNext (s : RaceState) : RaceAction → RaceState
  | .enterExclusive a => { s with windowOwner := some a }
  | .exitExclusive a =>
    if s.windowOwner == some a then { s with windowOwner := none } else s
  | .modify a =>
    match s.windowOwner with
    | some owner =>
      if owner != a then { s with overlapActors := some (owner, a) } else s
    | none => s

def raceStep (s : RaceState) (ev : RaceAction) (t : RaceState) : Prop :=
  t = raceNext s ev

private theorem runs_race_append {s t u : RaceState} {a b : List RaceAction}
    (h1 : TransitionSystem.Runs raceStep s a t)
    (h2 : TransitionSystem.Runs raceStep t b u) :
    TransitionSystem.Runs raceStep s (a ++ b) u := by
  induction h1 with
  | nil => exact h2
  | cons m _ ih => exact .cons m (ih h2)

structure ConcurrencyEvidence where
  inScope : Bool
  shared : Bool
  requiresExclusive : Bool
  events : List RaceAction
  deriving DecidableEq, Repr

def ConcurrencyEvidence.toRaceWindow (e : ConcurrencyEvidence) :
    RaceWindow RaceState RaceAction Unit Nat where
  synchronization := {
    step := raceStep
    inScope := fun _ => e.inScope = true
    shared := fun _ => e.shared = true
    requiresExclusive := fun _ => e.requiresExclusive = true
    requiresCoordination := fun _ => e.requiresExclusive = true
    overlaps := fun s _ a b =>
      (s.windowOwner = some a ∧ a ≠ b) ∨ s.overlapActors = some (a, b)
    used := fun _ _ _ => True
    attempted := fun _ _ _ => True
    coordinated := fun s _ => s.overlapActors = none
  }
  exclusiveWindow := fun s _ owner => s.windowOwner = some owner
  concurrent := fun s ev _ _ owner modifier =>
    s.windowOwner = some owner ∧ ev = .modify modifier ∧ owner ≠ modifier
  eventActor := fun ev a =>
    match ev with
    | .enterExclusive x | .exitExclusive x | .modify x => x = a
  modifies := fun _ ev _ _ =>
    match ev with
    | .modify _ => True
    | _ => False

private def findRaceWitness (s : RaceState) : List RaceAction → Bool
  | [] => false
  | ev :: rest =>
    match ev with
    | .modify modifier =>
      match s.windowOwner with
      | some owner =>
        if owner != modifier then true
        else findRaceWitness (raceNext s ev) rest
      | none => findRaceWitness (raceNext s ev) rest
    | _ => findRaceWitness (raceNext s ev) rest

private theorem findRaceWitness_sound {e : ConcurrencyEvidence}
    (hScope : e.inScope = true) (hShared : e.shared = true) (hExcl : e.requiresExclusive = true)
    (pref : List RaceAction) (rest : List RaceAction) (s : RaceState)
    (hRun : TransitionSystem.Runs raceStep RaceState.init pref s)
    (hW : findRaceWitness s rest = true) :
    ConcurrentExecutionRace e.toRaceWindow RaceState.init := by
  induction rest generalizing pref s with
  | nil => cases hW
  | cons ev tl ih =>
    unfold findRaceWitness at hW
    cases ev with
    | enterExclusive a =>
      exact ih (pref ++ [.enterExclusive a]) (raceNext s (.enterExclusive a))
        (runs_race_append hRun (.cons rfl (.nil _))) hW
    | exitExclusive a =>
      exact ih (pref ++ [.exitExclusive a]) (raceNext s (.exitExclusive a))
        (runs_race_append hRun (.cons rfl (.nil _))) hW
    | modify modifier =>
      cases hOwn : s.windowOwner with
      | none =>
        rw [hOwn] at hW
        exact ih (pref ++ [.modify modifier]) (raceNext s (.modify modifier))
          (runs_race_append hRun (.cons rfl (.nil _))) hW
      | some owner =>
        rw [hOwn] at hW
        by_cases hNe : owner = modifier
        · subst hNe
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hW
          exact ih (pref ++ [.modify owner]) (raceNext s (.modify owner))
            (runs_race_append hRun (.cons rfl (.nil _))) hW
        · exact ⟨pref, s, .modify modifier, raceNext s (.modify modifier), (), owner, modifier,
            hRun, rfl, hScope, hShared, hExcl, hOwn, ⟨hOwn, rfl, hNe⟩, hNe, rfl, trivial⟩

/-- Witness checker for CWE-362: checks if `e.events` contains a concrete interleaved
    modification by another actor while an exclusive window is open. -/
def checkConcurrentRace (e : ConcurrencyEvidence) : Bool :=
  e.inScope && e.shared && e.requiresExclusive && findRaceWitness RaceState.init e.events

theorem checkConcurrentRace_sound (e : ConcurrencyEvidence)
    (h : checkConcurrentRace e = true) :
    ConcurrentExecutionRace e.toRaceWindow RaceState.init := by
  unfold checkConcurrentRace at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hScope, hShared⟩, hExcl⟩, hW⟩
  exact findRaceWitness_sound hScope hShared hExcl [] e.events RaceState.init (.nil _) hW

/-- Lift CWE-362 -> CWE-662 (Improper Synchronization, i.e., `TransitionSystem.Vulnerable`). -/
theorem lift_362_to_662 {e : ConcurrencyEvidence}
    (h : ConcurrentExecutionRace e.toRaceWindow RaceState.init) :
    ImproperSynchronization e.toRaceWindow.synchronization RaceState.init :=
  concurrentRace_implies_improperSynchronization (fun _ _ _ _ _ _ hc => Or.inl ⟨hc.1, hc.2.2⟩) h

/-! ### CWE-367: Time-of-Check Time-of-Use (TOCTOU) Race Condition
    Constructs BOTH real `TransitionSystem.Runs` derivations (`initial -> beforeCheck` and
    `afterCheck -> beforeUse`) from an explicit trace witness. -/

inductive ToctouAction where
  | check
  | invalidate
  | restore
  | use
  deriving DecidableEq, Repr

structure ToctouState where
  holds : Bool
  deriving DecidableEq, Repr

def ToctouState.init : ToctouState := ⟨true⟩

def toctouNext (s : ToctouState) : ToctouAction → ToctouState
  | .check => s
  | .invalidate => ⟨false⟩
  | .restore => ⟨true⟩
  | .use => s

def toctouStep (s : ToctouState) (ev : ToctouAction) (t : ToctouState) : Prop :=
  t = toctouNext s ev

private theorem runs_toctou_append {s t u : ToctouState} {a b : List ToctouAction}
    (h1 : TransitionSystem.Runs toctouStep s a t)
    (h2 : TransitionSystem.Runs toctouStep t b u) :
    TransitionSystem.Runs toctouStep s (a ++ b) u := by
  induction h1 with
  | nil => exact h2
  | cons m _ ih => exact .cons m (ih h2)

structure ToctouEvidence where
  inScope : Bool
  events : List ToctouAction
  deriving DecidableEq, Repr

def ToctouEvidence.toCheckedUse (e : ToctouEvidence) :
    CheckedResourceUse ToctouState ToctouAction Unit Unit where
  step := toctouStep
  inScope := fun _ => e.inScope = true
  checks := fun s ev _ _ _ => ev = .check ∧ s.holds = true
  conclusionHolds := fun s _ _ => s.holds = true
  reliesOn := fun _ ev _ _ _ => ev = .use

private def findInvalidUse (s : ToctouState) : List ToctouAction → Bool
  | [] => false
  | ev :: rest =>
    match ev with
    | .use => if !s.holds then true else findInvalidUse (toctouNext s ev) rest
    | _ => findInvalidUse (toctouNext s ev) rest

private theorem findInvalidUse_sound (s : ToctouState) (rest : List ToctouAction)
    (h : findInvalidUse s rest = true) :
    ∃ between beforeUse after,
      TransitionSystem.Runs toctouStep s between beforeUse ∧
      beforeUse.holds = false ∧
      toctouStep beforeUse .use after := by
  induction rest generalizing s with
  | nil => cases h
  | cons ev tl ih =>
    unfold findInvalidUse at h
    cases ev with
    | use =>
      cases hH : s.holds
      · exact ⟨[], s, toctouNext s .use, .nil s, hH, rfl⟩
      · rw [hH] at h
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        rcases ih (toctouNext s .use) h with ⟨bet, bu, af, hRun, hF, hSt⟩
        exact ⟨.use :: bet, bu, af, .cons rfl hRun, hF, hSt⟩
    | check =>
      rcases ih (toctouNext s .check) h with ⟨bet, bu, af, hRun, hF, hSt⟩
      exact ⟨.check :: bet, bu, af, .cons rfl hRun, hF, hSt⟩
    | invalidate =>
      rcases ih (toctouNext s .invalidate) h with ⟨bet, bu, af, hRun, hF, hSt⟩
      exact ⟨.invalidate :: bet, bu, af, .cons rfl hRun, hF, hSt⟩
    | restore =>
      rcases ih (toctouNext s .restore) h with ⟨bet, bu, af, hRun, hF, hSt⟩
      exact ⟨.restore :: bet, bu, af, .cons rfl hRun, hF, hSt⟩

private def findToctouWitness (s : ToctouState) : List ToctouAction → Bool
  | [] => false
  | ev :: rest =>
    match ev with
    | .check =>
      if s.holds && findInvalidUse (toctouNext s .check) rest then true
      else findToctouWitness (toctouNext s ev) rest
    | _ => findToctouWitness (toctouNext s ev) rest

private theorem findToctouWitness_sound {e : ToctouEvidence} (hScope : e.inScope = true)
    (pref : List ToctouAction) (s : ToctouState) (rest : List ToctouAction)
    (hRun : TransitionSystem.Runs toctouStep ToctouState.init pref s)
    (hW : findToctouWitness s rest = true) :
    TimeOfCheckUseRace e.toCheckedUse ToctouState.init := by
  induction rest generalizing pref s with
  | nil => cases hW
  | cons ev tl ih =>
    unfold findToctouWitness at hW
    cases ev with
    | check =>
      cases hCond : (s.holds && findInvalidUse (toctouNext s .check) tl)
      · rw [hCond] at hW
        simp only [Bool.false_eq_true, ↓reduceIte] at hW
        exact ih (pref ++ [.check]) (toctouNext s .check)
          (runs_toctou_append hRun (.cons rfl (.nil _))) hW
      · simp only [Bool.and_eq_true] at hCond
        rcases hCond with ⟨hHolds, hInv⟩
        rcases findInvalidUse_sound (toctouNext s .check) tl hInv with ⟨bet, bu, af, hBet, hFalse, hUseStep⟩
        exact ⟨pref, s, .check, toctouNext s .check, bet, bu, .use, af, (), (),
          hRun, rfl, hScope, ⟨rfl, hHolds⟩, hHolds, hBet, by simp [ToctouEvidence.toCheckedUse, hFalse], hUseStep, rfl⟩
    | invalidate =>
      exact ih (pref ++ [.invalidate]) (toctouNext s .invalidate)
        (runs_toctou_append hRun (.cons rfl (.nil _))) hW
    | restore =>
      exact ih (pref ++ [.restore]) (toctouNext s .restore)
        (runs_toctou_append hRun (.cons rfl (.nil _))) hW
    | use =>
      exact ih (pref ++ [.use]) (toctouNext s .use)
        (runs_toctou_append hRun (.cons rfl (.nil _))) hW

/-- Witness checker for CWE-367: verifies a trace contains a passing `check`, followed by
    invalidation, followed by `use` relying on the stale check conclusion. -/
def checkToctou (e : ToctouEvidence) : Bool :=
  e.inScope && findToctouWitness ToctouState.init e.events

theorem checkToctou_sound (e : ToctouEvidence) (h : checkToctou e = true) :
    TimeOfCheckUseRace e.toCheckedUse ToctouState.init := by
  unfold checkToctou at h
  simp only [Bool.and_eq_true] at h
  exact findToctouWitness_sound h.1 [] ToctouState.init e.events (.nil _) h.2

end Vulnology.Adapters.Concurrency
