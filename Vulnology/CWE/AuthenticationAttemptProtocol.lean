import Vulnology.CWE.AuthenticationAttemptModel
import Vulnology.Theories.TransitionSystem

/-! A pure sliding-window restriction mechanism. The verifier is supplied by
the approved implementation; an absent result is an explicit audited error,
never an authentication failure or an implicit acceptance. Every invocation
appends its precise outcome, including invalid policy and regressing clocks. -/
namespace CWE.AuthenticationAttemptProtocol

structure Policy where
  width : Nat
  budget : Nat
  deriving DecidableEq

structure Request (Payload : Type u) where
  key : Nat
  moment : Nat
  payload : Payload
  deriving DecidableEq

structure State where
  clock : Nat
  events : List (AuthenticationAttemptEvent Nat)
  deriving DecidableEq

abbrev initial : State := ⟨0, []⟩

abbrev window (policy : Policy) (key moment : Nat) : AuthenticationAttemptWindow Nat :=
  ⟨key, moment, policy.width, policy.budget⟩

def count (policy : Policy) (events : List (AuthenticationAttemptEvent Nat)) (key moment : Nat) : Nat :=
  (window policy key moment).failedCount events

def record (state : State) (request : Request Payload) (verdict : AuthenticationAttemptVerdict) : State :=
  ⟨max state.clock request.moment, ⟨request.key, request.moment, verdict⟩ :: state.events⟩

def verdict (policy : Policy) (verify : Payload → Option Bool) (state : State) (request : Request Payload) :
    AuthenticationAttemptVerdict :=
  if policy.width = 0 ∨ policy.budget = 0 then .error .invalidPolicy
  else if request.moment < state.clock then .error .clockRegression
  else if policy.budget ≤ count policy state.events request.key request.moment then .blocked
  else match verify request.payload with
    | none => .error .missingVerifier
    | some true => .succeeded
    | some false => .failed

def repaired (policy : Policy) (verify : Payload → Option Bool) (state : State) (request : Request Payload) : State :=
  record state request (verdict policy verify state request)

abbrev Safe (policy : Policy) (state : State) : Prop :=
  (∀ event ∈ state.events, event.verdict = .failed → event.moment ≤ state.clock) ∧
    ∀ key moment, state.clock ≤ moment → count policy state.events key moment ≤ policy.budget

private theorem count_mono (events : List (AuthenticationAttemptEvent Nat)) (first second : AuthenticationAttemptEvent Nat → Bool)
    (implies : ∀ event ∈ events, second event = true → first event = true) :
    events.countP second ≤ events.countP first := by
  induction events with
  | nil => simp
  | cons event rest ih =>
      have next := ih (fun event member => implies event (List.mem_cons_of_mem _ member))
      have head := implies event (List.mem_cons_self)
      simp only [List.countP_cons]
      split <;> split <;> simp_all <;> omega

private theorem later_count_le (policy : Policy) (state : State) (key now later : Nat)
    (past : ∀ event ∈ state.events, event.verdict = .failed → event.moment ≤ state.clock)
    (present : state.clock ≤ now) (ordered : now ≤ later) :
    count policy state.events key later ≤ count policy state.events key now := by
  apply count_mono
  intro event member selected
  have selected : (window policy key later).Contains event := of_decide_eq_true selected
  apply decide_eq_true
  exact ⟨selected.1, selected.2.1, Nat.le_trans (past event member selected.2.1) present,
    Nat.lt_of_le_of_lt ordered selected.2.2.2⟩

private theorem nonfailure_count (policy : Policy) (state : State) (request : Request Payload)
    (result : AuthenticationAttemptVerdict) (notFailed : result ≠ .failed) (key moment : Nat) :
    count policy (record state request result).events key moment = count policy state.events key moment := by
  simp [count, AuthenticationAttemptWindow.failedCount, record, List.countP_cons,
    AuthenticationAttemptWindow.Contains, window, notFailed]

private theorem record_nonfailure_safe (policy : Policy) (state : State) (request : Request Payload)
    (result : AuthenticationAttemptVerdict) (notFailed : result ≠ .failed) (safe : Safe policy state) :
    Safe policy (record state request result) := by
  constructor
  · intro event member failed
    simp only [record, List.mem_cons] at member
    rcases member with equal | member
    · subst event
      exact (notFailed failed).elim
    · exact Nat.le_trans (safe.1 event member failed) (Nat.le_max_left _ _)
  · intro key moment later
    rw [nonfailure_count policy state request result notFailed]
    exact safe.2 key moment (Nat.le_trans (Nat.le_max_left _ _) later)

theorem initial_safe (policy : Policy) : Safe policy initial := by
  constructor
  · simp [initial]
  · simp [initial, count, AuthenticationAttemptWindow.failedCount]

theorem repaired_preserves (policy : Policy) (verify : Payload → Option Bool) (state : State) (request : Request Payload)
    (safe : Safe policy state) : Safe policy (repaired policy verify state request) := by
  unfold repaired verdict
  split
  · exact record_nonfailure_safe _ _ _ _ (by decide) safe
  · split
    · exact record_nonfailure_safe _ _ _ _ (by decide) safe
    · rename_i validPolicy forward
      split
      · exact record_nonfailure_safe _ _ _ _ (by decide) safe
      · rename_i available
        split
        · exact record_nonfailure_safe _ _ _ _ (by decide) safe
        · exact record_nonfailure_safe _ _ _ _ (by decide) safe
        · constructor
          · intro event member failed
            simp only [record, List.mem_cons] at member
            rcases member with equal | member
            · subst event
              exact Nat.le_max_right _ _
            · exact Nat.le_trans (safe.1 event member failed) (Nat.le_max_left _ _)
          · intro key moment later
            have ordered : state.clock ≤ request.moment := Nat.le_of_not_gt forward
            have lower : request.moment ≤ moment := Nat.le_trans (Nat.le_max_right _ _) later
            simp only [record, count, AuthenticationAttemptWindow.failedCount, List.countP_cons]
            split
            · rename_i selected
              have sameKey : request.key = key := (of_decide_eq_true selected).1
              have monotone := later_count_le policy state key request.moment moment safe.1 ordered lower
              have under : count policy state.events key request.moment < policy.budget := by
                simpa [sameKey] using (Nat.lt_of_not_ge available)
              change count policy state.events key moment + 1 ≤ policy.budget
              omega
            · change count policy state.events key moment + 0 ≤ policy.budget
              exact Nat.le_trans (by omega) (safe.2 key moment (Nat.le_trans (Nat.le_max_left _ _) later))

abbrev Step (policy : Policy) (verify : Payload → Option Bool) (state : State) (request : Request Payload) (next : State) : Prop :=
  next = repaired policy verify state request

theorem all_finite_traces_safe (policy : Policy) (verify : Payload → Option Bool) {events final}
    (run : TransitionSystem.Runs (Step policy verify) initial events final) : Safe policy final := by
  apply TransitionSystem.invariant (safe := Safe policy) _ (initial_safe policy) run
  intro state request next step safe
  subst next
  exact repaired_preserves policy verify state request safe

end CWE.AuthenticationAttemptProtocol
