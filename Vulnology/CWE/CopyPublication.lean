import Vulnology.CWE.RaceCWE362
import Vulnology.CWE.CWE732CriticalResourcePermissions

/-! A trace identifies one destination version and its initial permission
assignment throughout the copy. A potentially exposed incomplete copy and the
catalogue's complete composite finding have different evidence requirements. -/
namespace CWE.CopyPublication

inductive Kind where | copy | clone deriving DecidableEq, Repr

structure Job (Resource Actor : Type) where
  kind : Kind
  source : Resource
  destination : Resource
  owner : Actor
  started : Nat
  completed : Nat
  /-- First time the intended access restriction actually takes effect. -/
  restricted : Nat
  deriving DecidableEq, Repr

structure Window (Key State Grant Actor Action : Type) where
  job : Key
  before : State
  tick : Nat
  grant : Grant
  observer : Actor
  action : Action

variable {K S E G R A X : Type}

structure Model (Key State Event Grant Resource Actor Action : Type) where
  jobs : Key → Option (Job Resource Actor)
  initial : Key → State
  atTick : Key → State → Nat → Prop
  governs : Key → State → Grant → Prop
  outsideSphere : Actor → Actor → Prop
  accessible : State → Actor → Resource → Action → Prop
  permissions : CriticalPermissions Grant Actor Resource Action
  race : RaceWindow State Event Resource Actor
  /-- This event exercises the same grant and action in the audited copy. -/
  exercises : Key → State → Event → State → Grant → Action → Prop

abbrev DelayedAt (start tick finish restricted : Nat) : Prop :=
  start ≤ tick ∧ tick < finish ∧ finish ≤ restricted

abbrev Job.delayed (j : Job R A) (t : Nat) : Prop :=
  DelayedAt j.started t j.completed j.restricted

abbrev Model.Exposed (m : Model K S E G R A X) (w : Window K S G A X) (j : Job R A) : Prop :=
  m.jobs w.job = some j ∧ j.source ≠ j.destination ∧ j.delayed w.tick ∧
  m.atTick w.job w.before w.tick ∧ m.governs w.job w.before w.grant ∧ m.outsideSphere j.owner w.observer ∧
  m.permissions.assignment.inScope w.grant ∧ m.permissions.assignment.occurred w.grant ∧
  m.permissions.assignment.target w.grant = j.destination ∧
  m.permissions.assignment.UnintendedGrant w.grant w.observer w.action ∧
  m.accessible w.before w.observer j.destination w.action

abbrev Model.ConcurrentChange (m : Model K S E G R A X) (w : Window K S G A X) (j : Job R A) : Prop :=
  ∃ events event after, m.race.ModificationAt (m.initial w.job) events w.before event after j.destination j.owner w.observer ∧
    m.exercises w.job w.before event after w.grant w.action

abbrev _root_.CWE.PermissionRaceDuringCopy (m : Model K S E G R A X) (w : Window K S G A X) : Prop :=
  ∃ j, m.Exposed w j ∧ m.permissions.critical j.destination ∧ m.permissions.readOrModify w.action ∧
    m.ConcurrentChange w j

theorem to_362 {m : Model K S E G R A X} {w : Window K S G A X}
    (found : PermissionRaceDuringCopy m w) : ConcurrentExecutionRace m.race (m.initial w.job) := by
  obtain ⟨j, _, _, _, events, event, after, change, _⟩ := found
  exact ⟨events, w.before, event, after, j.destination, j.owner, w.observer, change⟩

theorem to_732 {m : Model K S E G R A X} {w : Window K S G A X}
    (found : PermissionRaceDuringCopy m w) : IncorrectCriticalResourcePermissions m.permissions w.grant := by
  obtain ⟨j, ⟨_, _, _, _, _, _, inScope, occurred, target, grant, _⟩, critical, action, _⟩ := found
  exact ⟨inScope, occurred, target.symm ▸ critical, w.observer, w.action, action, grant⟩

theorem no_change {m : Model K S E G R A X} {w : Window K S G A X}
    (absent : ∀ j, m.jobs w.job = some j → ¬ m.ConcurrentChange w j) : ¬ PermissionRaceDuringCopy m w := by
  rintro ⟨j, exposed, _, _, changed⟩
  exact absent j exposed.1 changed

theorem no_exposure {m : Model K S E G R A X} {w : Window K S G A X}
    (privateCopy : ∀ j, m.jobs w.job = some j → ¬ m.Exposed w j) : ¬ PermissionRaceDuringCopy m w :=
  fun ⟨j, e, _⟩ => privateCopy j e.1 e

theorem early_restriction {j : Job R A} {t : Nat} (early : j.restricted ≤ j.started) :
    ¬ j.delayed t := by
  obtain ⟨_, _, _, _, start, finish, restricted⟩ := j
  simp only [Job.delayed, DelayedAt] at *
  omega

theorem secured_at_creation {m : Model K S E G R A X} {w : Window K S G A X}
    (policy : ∀ j, m.jobs w.job = some j → j.restricted ≤ j.started) : ¬ PermissionRaceDuringCopy m w :=
  no_exposure (fun j h e => early_restriction (policy j h) e.2.2.1)

theorem isolated {m : Model K S E G R A X} {w : Window K S G A X}
    (privateStage : ∀ j, m.jobs w.job = some j → m.outsideSphere j.owner w.observer →
      ¬ m.accessible w.before w.observer j.destination w.action) : ¬ PermissionRaceDuringCopy m w := by
  apply no_exposure
  intro j h
  rintro ⟨_, _, _, _, _, outside, _, _, _, _, access⟩
  exact privateStage j h outside access

theorem race_without_copy {m : Model K S E G R A X} {w : Window K S G A X}
    (race : ConcurrentExecutionRace m.race (m.initial w.job)) (unknown : m.jobs w.job = none) :
    ConcurrentExecutionRace m.race (m.initial w.job) ∧ ¬ PermissionRaceDuringCopy m w := by
  refine ⟨race, no_exposure ?_⟩
  intro j recorded
  rw [unknown] at recorded
  cases recorded

end CWE.CopyPublication
