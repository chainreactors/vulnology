import Vulnology.Theories.Material
import Vulnology.CWE.CWE663ConcurrentNonReentrantCall

namespace CWE.LoginCall

inductive Operation where
  | getlogin | getlogin_r | other
  deriving DecidableEq, Lean.FromJson

/-- The membership observation is taken at the selected call in one process.
The caller may use a private buffer and the result may be an error. -/
structure Context (Call Thread : Type) where
  entered : Call → Option (Operation × Thread)
  live : Call → Thread → Prop

end CWE.LoginCall

namespace CWE

def UseOfGetloginInMultithreadedApplication (m : LoginCall.Context C T) (c : C) : Prop :=
  ∃ caller peer, m.entered c = some (.getlogin,caller) ∧ m.live c caller ∧ m.live c peer ∧ peer ≠ caller

namespace LoginCall

structure Observation where
  entered : Option (Operation × Nat)
  threads : List Nat

def Observation.context (e : Observation) : Context Unit Nat where
  entered _ := e.entered
  live _ t := t ∈ e.threads

def check (e : Observation) : Bool :=
  match e.entered with
  | some (.getlogin,caller) => e.threads.contains caller && e.threads.any (· != caller)
  | _ => false

theorem check_iff (e : Observation) :
    check e = true ↔ UseOfGetloginInMultithreadedApplication e.context () := by
  rcases e with ⟨call,threads⟩
  cases call with
  | none => simp [check,UseOfGetloginInMultithreadedApplication,Observation.context]
  | some pair =>
    rcases pair with ⟨operation,caller⟩
    cases operation <;> simp [check,UseOfGetloginInMultithreadedApplication,Observation.context,and_assoc,
      exists_and_left]

instance (e : Observation) : Decidable (UseOfGetloginInMultithreadedApplication e.context ()) :=
  decidable_of_iff _ (check_iff e)

/-- This witness binds the call to the selected occurrence in a valid history.
The competing opportunity must concern the same live invocation and resource. -/
structure Overlap {M E F R T : Type} (p : ConcurrentInvocation M E F Operation R)
    (initial : M) (selected : TransitionSystem.History.Move M E → Prop)
    (owner : F → T) (caller peer : T) where
  history : List (TransitionSystem.History.Move M E)
  finalState : M
  call : TransitionSystem.History.Move M E
  opportunity : TransitionSystem.History.Move M E
  first : Nat
  second : Nat
  parent : F
  original : F
  competitor : F
  resource : R
  valid : TransitionSystem.History.Valid p.step initial history finalState
  callAt : history[first]? = some call
  nextAt : history[second]? = some opportunity
  ordered : first < second
  attributed : selected call
  owners : owner original = caller ∧ owner competitor = peer
  invoked : p.invokes call.before call.event call.after parent original .getlogin resource
  active : p.active opportunity.before original
  competing : p.competing opportunity.before original competitor
  accesses : (∃ nested, p.invokes opportunity.before opportunity.event opportunity.after competitor nested .getlogin resource) ∨
    p.influences opportunity.before opportunity.event opportunity.after competitor resource

theorem to_663 {C T M E F R : Type} {m : Context C T} {c : C} {p : ConcurrentInvocation M E F Operation R}
    {initial : M} {selected : C → TransitionSystem.History.Move M E → Prop} {owner : F → T}
    (bad : UseOfGetloginInMultithreadedApplication m c) (implementation : p.nonReentrantFunction .getlogin)
    (overlaps : ∀ caller peer, m.entered c = some (.getlogin,caller) → m.live c caller → m.live c peer →
      peer ≠ caller → Nonempty (Overlap p initial (selected c) owner caller peer)) :
    ConcurrentNonReentrantCall p initial := by
  obtain ⟨caller,peer,entered,live,also,different⟩ := bad
  obtain ⟨w⟩ := overlaps caller peer entered live also different
  exact ⟨w.history,w.finalState,w.first,w.second,w.call,w.opportunity,w.parent,w.original,w.competitor,
    .getlogin,w.resource,w.valid,w.callAt,w.nextAt,w.ordered,w.invoked,implementation,w.active,w.competing,w.accesses⟩

def parked : Observation := ⟨some (.getlogin,0),[0,1]⟩

theorem parked_without_competition {M E F R : Type} (p : ConcurrentInvocation M E F Operation R) (i : M)
    (parkedPeer : ∀ state original competitor, ¬ p.competing state original competitor) :
    UseOfGetloginInMultithreadedApplication parked.context () ∧ ¬ ConcurrentNonReentrantCall p i :=
  ⟨by decide,no_competition_excludes_concurrent_call parkedPeer⟩

end LoginCall
end CWE
