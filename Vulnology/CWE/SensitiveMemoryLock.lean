import Vulnology.CWE.InformationExposure
import Vulnology.CWE.ExclusiveResourceLock

namespace CWE.MemoryLock

/-- A range belongs to one allocation lifetime. The observation establishes
the effective page protection while this information remains stored. -/
structure Storage (Occurrence Range Information : Type) where
  content : InformationContent Occurrence Range Information
  memory : Occurrence → Range → Prop
  protectedAt : Occurrence → Range → Option Bool

end CWE.MemoryLock

namespace CWE

def SensitiveDataStorageInImproperlyLockedMemory (m : MemoryLock.Storage O R I) (o : O) : Prop :=
  ∃ range value, m.content.SensitiveAt o range value ∧ m.memory o range ∧ m.protectedAt o range = some false

namespace MemoryLock

/-- Each element describes the pages of the selected nonempty byte range at
one observation while stored. Unknown inputs cannot establish that all
pages were locked. Any known unprotected page suffices to refute coverage. -/
def coverage (pages : List (Option Bool)) : Option Bool :=
  if pages.contains (some false) then some false
  else if !pages.isEmpty && pages.all (· == some true) then some true
  else none

structure Assessment where
  stored : Bool
  sensitivity : Option Bool
  pages : List (Option Bool)

def Assessment.model (e : Assessment) : Storage Unit Unit Unit where
  content := ⟨fun _ => True, fun _ _ => e.stored = true, fun _ _ => True, fun _ => e.sensitivity = some true⟩
  memory _ _ := True
  protectedAt _ _ := coverage e.pages

theorem Assessment.violation_iff (e : Assessment) :
    SensitiveDataStorageInImproperlyLockedMemory e.model () ↔
    e.stored = true ∧ e.sensitivity = some true ∧ coverage e.pages = some false := by
  simp [SensitiveDataStorageInImproperlyLockedMemory,InformationContent.SensitiveAt,Assessment.model,and_assoc]

instance (e : Assessment) : Decidable (SensitiveDataStorageInImproperlyLockedMemory e.model ()) :=
  decidable_of_iff _ e.violation_iff.symm

/-- The broader parent uses an exclusivity contract. A page pin is an
anti-paging measure; its relationship to correct exclusive protection is
an additional obligation for the same resource and point of use. -/
theorem to_413 {O R I L : Type} {m : Storage O R I} {o : O} (arrangements : List L)
    (exclusive : R → O → Prop) (correct : R → O → L → Prop)
    (bad : SensitiveDataStorageInImproperlyLockedMemory m o)
    (needs : ∀ range value, m.content.SensitiveAt o range value → m.memory o range → exclusive range o)
    (protects : ∀ range lock, lock ∈ arrangements → correct range o lock → m.protectedAt o range ≠ some false) :
    ∃ range, ImproperResourceLocking (LockOperation.mk range (some o)) arrangements exclusive correct := by
  obtain ⟨r,v,content,memory,unprotected⟩ := bad
  refine ⟨r,needs r v content memory,?_⟩
  rintro ⟨l,member,valid⟩
  exact protects r l member valid unprotected

def unpinned : Assessment := ⟨true,some true,[some true,some false]⟩

theorem no_exclusive_access {L : Type} (arrangements : List L) (correct : Unit → Unit → L → Prop) :
    SensitiveDataStorageInImproperlyLockedMemory unpinned.model () ∧
    ¬ ImproperResourceLocking (LockOperation.mk () (some ())) arrangements (fun _ _ => False) correct :=
  ⟨by decide,fun h => h.1⟩

theorem no_disclosure {A : Type} (access : InformationExposure Unit Unit Unit A)
    (unavailable : ∀ a, ¬ access.obtainable () () a ()) :
    SensitiveDataStorageInImproperlyLockedMemory unpinned.model () ∧ ¬ ExposureOfSensitiveInformation access () := by
  refine ⟨by decide,?_⟩
  rintro ⟨_,_,actor,_,obtained,_⟩
  exact unavailable actor obtained

end MemoryLock
end CWE
