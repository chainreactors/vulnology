import Vulnology.CWE.SingletonSynchronization

namespace CWE.SingletonExamples

/-- Each completed construction increments the count. A client may still
return the same published identity on every access. -/
def counted (guard isClass threaded : Prop) : SingletonCreation Nat Unit Unit where
  step s _ t := t = s + 1
  pattern := True
  classScope := isClass
  multithreaded := threaded
  creates _ := True
  guarded _ := guard
  completed := id

theorem twice (guard isClass threaded : Prop) : (counted guard isClass threaded).Repeated 0 :=
  ⟨[(), ()], 2, .cons (t := 1) rfl (.cons (t := 2) rfl (.nil _)), by exact Nat.lt_succ_self 1⟩

theorem scopes :
    UnsynchronizedSingletonCreation (counted False False True) ∧
    ¬ ImproperSingletonClassCreation (counted False False True) 0 ∧
    ¬ UnsynchronizedSingletonCreation (counted False True False) ∧
    ImproperSingletonClassCreation (counted False True False) 0 :=
  ⟨⟨trivial, trivial, (), trivial, id⟩, fun h => h.2.1, fun h => h.2.1,
    trivial, trivial, Or.inr (twice ..)⟩

/-- No use occurs before the entry is reached. After activation, accesses
can be serial and all may attempt synchronization. -/
def serial (active attempted : Bool) : SynchronizationProtocol Nat Unit Unit Bool where
  step s _ t := if active then t = s + 1 else False
  inScope _ := True
  shared _ := True
  requiresExclusive _ := True
  requiresCoordination _ := True
  overlaps _ _ _ _ := False
  used s _ _ := 0 < s
  attempted _ _ _ := attempted = true
  coordinated _ _ := True

theorem serial_exclusive (active attempted) : ¬ ImproperSynchronization (serial active attempted) 0 := by
  rintro ⟨_, _, _, violated⟩
  exact violated (fun _ _ _ _ _ _ overlap => False.elim overlap)

theorem dormant_missing : ¬ MissingSynchronization (serial false false) 0 := by
  rintro ⟨_, _, run, _, _, _, _, _, used, _⟩
  cases run with
  | nil => exact (Nat.lt_irrefl 0) used
  | cons step _ => exact step

theorem attempted_missing : ¬ MissingSynchronization (serial true true) 0 :=
  coordinatedAccessAttempted_excludes_missingSynchronization (fun _ _ _ _ _ _ => rfl)

def dormant : SingletonCreation Nat Unit Unit := { counted False False True with step := (serial false false).step }

theorem resource_boundaries : UnsynchronizedSingletonCreation dormant ∧
    ¬ MissingSynchronization (serial false false) 0 ∧ ¬ ImproperSynchronization (serial false false) 0 :=
  ⟨⟨trivial, trivial, (), trivial, id⟩, dormant_missing, serial_exclusive false false⟩

theorem class_boundaries : ImproperSingletonClassCreation (counted True True True) 0 ∧
    ¬ UnsynchronizedSingletonCreation (counted True True True) ∧
    ¬ MissingSynchronization (serial true true) 0 ∧ ¬ ImproperSynchronization (serial true true) 0 :=
  ⟨⟨trivial, trivial, Or.inr (twice ..)⟩, fun ⟨_, _, _, _, absent⟩ => absent trivial,
    attempted_missing, serial_exclusive true true⟩

end CWE.SingletonExamples
