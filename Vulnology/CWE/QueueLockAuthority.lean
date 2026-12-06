import Vulnology.Theories.Material
import Vulnology.CWE.ExternalLockControl
import Vulnology.CWE.QueueLockObservation
import Vulnology.Theories.SourceInspectionRule

namespace CWE.QueueLock.Authority

structure Review extends QueueLock.Review where
  deployment : String
  lock : String
  controllers : Option (List String)
  permittedActors : Option (List String)
  deriving Lean.FromJson

inductive Error where
  | observation (why : QueueLock.Error)
  | unknownDeployment | differentLock | unknownControllers | unknownSphere | invalidNames | missingState
  deriving DecidableEq

structure Evidence where
  queried : List (LockPresenceObservation String Nat)
  states : List (String × Nat × Bool)
  lock : String
  controllers : List String
  permittedActors : List String

def Evidence.state (e : Evidence) (lock : String) (moment : Nat) : Option Bool := do
  let r ← e.states.find? fun r => r.1 == lock && r.2.1 == moment
  return r.2.2

def Evidence.authority (e : Evidence) : LockControl String Nat String where
  state := e.state
  influences l _ a := l = e.lock ∧ a ∈ e.controllers
  inSphere l _ a := l = e.lock ∧ a ∈ e.permittedActors

abbrev Evidence.violation (e : Evidence) := UnrestrictedExternallyAccessibleLock e.authority e.lock e.queried

theorem Evidence.iff_audit (e : Evidence) : e.violation ↔
    (∃ c ∈ e.queried, c.lock = e.lock ∧ e.state e.lock c.moment = some c.present) ∧
      ∃ actor ∈ e.controllers, actor ∉ e.permittedActors := by
  constructor
  · rintro ⟨c,mem,same,check,a,⟨_,capable⟩,outside⟩
    exact ⟨⟨c,mem,same,check⟩,a,capable,fun h => outside ⟨rfl,h⟩⟩
  · rintro ⟨⟨c,mem,same,check⟩,a,capable,out⟩
    exact ⟨c,mem,same,check,a,⟨rfl,capable⟩,fun h => out h.2⟩

private def named (s : String) := !s.toList.all Char.isWhitespace

def inspect (r : QueueLock.Receipt) (src sr rr : String) (a : Review) : Except Error Evidence := do
  let o ← (QueueLock.observe r src sr rr a.toReview).mapError Error.observation
  if !named a.deployment then throw .unknownDeployment
  if a.lock != o.protecting then throw .differentLock
  let controllers ← CheckedInput.require .unknownControllers a.controllers
  let allowed ← CheckedInput.require .unknownSphere a.permittedActors
  if !controllers.Nodup || !allowed.Nodup || !(controllers ++ allowed).all named then throw .invalidNames
  let mut queries := []
  let mut states := []
  if r.enforce && r.«when» == 1 then
    for (lock,t,answer) in o.checks do
      let event ← CheckedInput.require .missingState r.events[t]?
      queries := ⟨lock,t,answer⟩ :: queries
      states := (lock,t,event.before.contains lock) :: states
  return ⟨queries,states,o.protecting,controllers,allowed⟩

def rule : SourceInspection.Rule QueueLock.Receipt Review Error Evidence where
  inspect := inspect
  meaning := Evidence.violation
  decideMeaning e := decidable_of_iff _ e.iff_audit.symm

end CWE.QueueLock.Authority
