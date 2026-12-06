import Vulnology.CWE.SynchronizationModel

namespace CWE

/-- Storage identities and participants belong to one execution domain. A peer
is another thread able to access this very datum concurrently. This includes
workers supplied by a framework, independently of the storage declaration. -/
structure ThreadSharedData (Resource Actor : Type) where
  datum : Resource → Prop
  peers : Resource → Actor → Actor → Prop

namespace ThreadSharedData
variable {S E R A : Type}

def Access (d : ThreadSharedData R A) (p : SynchronizationProtocol S E R A)
    (state : S) (r : R) (a b : A) : Prop :=
  d.datum r ∧ p.inScope r ∧ p.shared r ∧ d.peers r a b ∧ a ≠ b ∧
    p.requiresCoordination r ∧ p.used state r a

def Unprotected (p : SynchronizationProtocol S E R A) (state : S) (r : R) (a : A) : Prop :=
  ¬ p.attempted state r a ∨ ¬ p.coordinated state r

end ThreadSharedData

def UnsynchronizedAccessToSharedData (d : ThreadSharedData R A) (p : SynchronizationProtocol S E R A)
    (initial : S) : Prop :=
  ∃ trace s, TransitionSystem.Runs p.step initial trace s ∧
    ∃ r a b, d.Access p s r a b ∧ ThreadSharedData.Unprotected p s r a

namespace ThreadSharedData
variable {S E R A : Type} {d : ThreadSharedData R A} {p : SynchronizationProtocol S E R A} {i : S}

theorem protected_accesses
    (protectedAccess : ∀ tr s, TransitionSystem.Runs p.step i tr s → ∀ r a b,
      d.Access p s r a b → p.attempted s r a ∧ p.coordinated s r) :
    ¬ UnsynchronizedAccessToSharedData d p i := by
  rintro ⟨tr,s,run,r,a,b,access,fault⟩
  obtain ⟨attempt,correct⟩ := protectedAccess tr s run r a b access
  exact fault.elim (fun h => h attempt) (fun h => h correct)

theorem no_thread_peer (separate : ∀ r a b, d.datum r → d.peers r a b → a = b) :
    ¬ UnsynchronizedAccessToSharedData d p i := by
  rintro ⟨_,_,_,r,a,b,⟨datum,_,_,peers,distinct,_,_⟩,_⟩
  exact distinct (separate r a b datum peers)

theorem excluded_by_protocol (covered : ¬ MissingSynchronization p i)
    (correct : ¬ IncorrectSynchronization p i) : ¬ UnsynchronizedAccessToSharedData d p i := by
  apply protected_accesses
  intro tr s run r a b access
  obtain ⟨_,scope,shared,_,_,required,used⟩ := access
  have attempt : p.attempted s r a := Classical.byContradiction
    (fun h => covered ⟨tr,s,run,r,a,scope,shared,required,used,h⟩)
  refine ⟨attempt, Classical.byContradiction (fun h => correct ?_)⟩
  exact ⟨tr,s,run,r,a,scope,shared,required,used,attempt,fun all => h (all tr s run)⟩

/-- A synchronization attempt can be inadequate. The 820 transfer needs
an independent link from an attempted access to its applicable guarantee. -/
theorem missing_parent (bad : UnsynchronizedAccessToSharedData d p i)
    (attemptsSuffice : ∀ tr s, TransitionSystem.Runs p.step i tr s → ∀ r a b,
      d.Access p s r a b → p.attempted s r a → p.coordinated s r) : MissingSynchronization p i := by
  obtain ⟨tr,s,run,r,a,b,access,fault⟩ := bad
  have sufficient := attemptsSuffice tr s run r a b access
  obtain ⟨_,scope,shared,_,_,required,used⟩ := access
  refine ⟨tr,s,run,r,a,scope,shared,required,used,?_⟩
  intro attempt
  exact fault.elim (fun h => h attempt) (fun h => h (sufficient attempt))

theorem exclusive_parent (bad : UnsynchronizedAccessToSharedData d p i)
    (conflict : ∀ tr s, TransitionSystem.Runs p.step i tr s → ∀ r a b,
      d.Access p s r a b → Unprotected p s r a → p.requiresExclusive r ∧ p.overlaps s r a b) :
    ImproperSynchronization p i := by
  obtain ⟨tr,s,run,r,a,b,access,fault⟩ := bad
  obtain ⟨required,overlap⟩ := conflict tr s run r a b access fault
  obtain ⟨_,scope,shared,_,distinct,_,_⟩ := access
  exact ⟨tr,s,run,fun safe => distinct (safe r scope shared required a b overlap)⟩

end ThreadSharedData
end CWE
