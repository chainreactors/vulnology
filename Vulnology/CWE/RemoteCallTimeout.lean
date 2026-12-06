namespace CWE

/-- An applicable deadline at the operation. Units are fixed by the API.
An inherited finite deadline is effective even if the call sets none locally. -/
inductive CallTimeout where
  | absent | infinite | finite (budget : Nat)
  deriving DecidableEq

def CallTimeout.unbounded : CallTimeout → Prop
  | .absent | .infinite => True
  | .finite _ => False

instance (t : CallTimeout) : Decidable t.unbounded := by
  cases t <;> dsimp [CallTimeout.unbounded] <;> infer_instance

/-- The invocation includes the exact operation and target. An observation of
an unrelated timer, a missing receipt or elapsed wall time supplies no limit. -/
structure RemoteAccess (Invocation Resource : Type) where
  calls : Invocation → Resource → Prop
  synchronous : Invocation → Prop
  remote : Invocation → Resource → Prop
  effective : Invocation → Resource → CallTimeout → Prop

def SynchronousAccessWithoutTimeout (m : RemoteAccess I R) (i : I) : Prop :=
  ∃ r limit, m.calls i r ∧ m.synchronous i ∧ m.remote i r ∧ m.effective i r limit ∧ limit.unbounded

theorem RemoteAccess.bounded {m : RemoteAccess I R} {i : I}
    (finite : ∀ r limit, m.calls i r → m.synchronous i → m.remote i r → m.effective i r limit →
      ∃ budget, limit = .finite budget) : ¬ SynchronousAccessWithoutTimeout m i := by
  rintro ⟨r,t,ran,sync,remote,used,unbounded⟩
  obtain ⟨_,rfl⟩ := finite r t ran sync remote used
  exact unbounded

def RemoteAccess.observed (sync remote : Prop) (timeout : CallTimeout) : RemoteAccess Unit Unit where
  calls _ _ := True
  synchronous _ := sync
  remote _ _ := remote
  effective _ _ t := t = timeout

theorem RemoteAccess.observed_iff (sync remote : Prop) (t : CallTimeout) :
    SynchronousAccessWithoutTimeout (observed sync remote t) () ↔ sync ∧ remote ∧ t.unbounded := by
  constructor
  · rintro ⟨_,_,_,s,r,rfl,u⟩
    exact ⟨s,r,u⟩
  · rintro ⟨s,r,u⟩
    exact ⟨(),t,trivial,s,r,rfl,u⟩

end CWE
