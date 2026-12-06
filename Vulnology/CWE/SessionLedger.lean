import Vulnology.CWE.SessionDataBoundary
import Vulnology.Theories.TransitionSystem

namespace CWE.SessionLedger

structure Entry (Session Value : Type) where
  owner : Session
  value : Value

structure Delivery (Session Value : Type) where
  selected : Entry Session Value
  recipient : Session
  disposition : SessionDisposition

structure State (Session Value : Type) where
  atKey : Session → Option (Entry Session Value)
  last : Option (Delivery Session Value)

inductive Action (Session Value : Type) where
  | write (key : Session) (value : Value)
  | read (key : Session) (as : SessionDisposition)

def initial : State S V := ⟨fun _ => none, none⟩

def State.apply [DecidableEq S] (s : State S V) : Action S V → State S V
  | .write key value => {s with atKey := fun k => if k = key then some ⟨key,value⟩ else s.atKey k}
  | .read key mode => {s with last := (s.atKey key).map fun record => ⟨record,key,mode⟩}

abbrev step [DecidableEq S] (s : State S V) (a : Action S V) (t : State S V) := t = s.apply a

def State.isolated (s : State S V) : Prop :=
  (∀ key data, s.atKey key = some data → data.owner = key) ∧
    ∀ delivery, s.last = some delivery → delivery.selected.owner = delivery.recipient

theorem preserves [DecidableEq S] (s : State S V) (a : Action S V) (t : State S V)
    (move : step s a t) (h : s.isolated) : t.isolated := by
  subst t
  cases a with
  | write key v =>
    refine ⟨?_,h.2⟩
    intro k d lookup
    by_cases same : k = key
    · subst k
      simp [State.apply] at lookup
      exact lookup ▸ rfl
    · exact h.1 k d (by simpa [State.apply,same] using lookup)
  | read key mode =>
    refine ⟨h.1,?_⟩
    intro deliver observed
    cases eq : s.atKey key with
    | none => simp [State.apply,eq] at observed
    | some d =>
      simp [State.apply,eq] at observed
      exact observed ▸ h.1 key d eq

def boundary (S V : Type) : SessionDataBoundary (State S V) S V where
  separate _ a b _ _ := a ≠ b
  selected s a b v := ∃ k, s.last = some ⟨⟨a,v⟩,b,k⟩
  completed s b v k := ∃ a, s.last = some ⟨⟨a,v⟩,b,k⟩

theorem safe [DecidableEq S] {start finish : State S V} (initially : start.isolated)
    {events} (run : TransitionSystem.Runs step start events finish) :
    ¬ ExposureOfDataElementToWrongSession (boundary S V) finish := by
  have isolated := TransitionSystem.invariant preserves initially run
  apply SessionDataBoundary.same_session_excludes
  rintro a b d ⟨k,h⟩
  exact isolated.2 ⟨⟨a,d⟩,b,k⟩ h

theorem fresh_isolated : (initial : State S V).isolated := by
  constructor <;> intros <;> contradiction

end CWE.SessionLedger
