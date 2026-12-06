import Vulnology.Theories.SpecifiedBehavior
import Vulnology.CWE.SharedStateConsistency

namespace CWE.AdminInventory

structure Model (Snapshot Entity Identity : Type) where
  administrative : Snapshot → Prop
  relevant : Snapshot → Entity → Prop
  operatingSystem : Snapshot → Entity → Option Identity
  presented : Snapshot → Entity → Option (Option Identity)

variable {S E I : Type}

def Model.contract (m : Model S E I) : SpecifiedBehavior.Model S E I (Option I) where
  inScope := m.administrative
  specified s e identity := m.relevant s e ∧ m.operatingSystem s e = some identity
  performs s e _ view := m.presented s e = some view
  conforms _ _ identity view := view = some identity

def _root_.CWE.InconsistentAdministrativeOperatingSystemView (m : Model S E I) (s : S) : Prop :=
  SpecifiedBehavior.Violation m.contract s

theorem mismatch {m : Model S E I} {s e identity view}
    (admin : m.administrative s) (relevant : m.relevant s e) (existsInOS : m.operatingSystem s e = some identity)
    (shown : m.presented s e = some view) (wrong : view ≠ some identity) :
    InconsistentAdministrativeOperatingSystemView m s :=
  ⟨admin,e,identity,view,⟨relevant,existsInOS⟩,shown,wrong⟩

theorem accurate {m : Model S E I} {s}
    (same : ∀ e id view, m.relevant s e → m.operatingSystem s e = some id →
      m.presented s e = some view → view = some id) : ¬ InconsistentAdministrativeOperatingSystemView m s := by
  apply SpecifiedBehavior.conforming_performances_exclude_violation
  exact fun e id view req shown => same e id view req.1 req.2 shown

theorem no_presentation {m : Model S E I} {s}
    (unknown : ∀ e, m.presented s e = none) : ¬ InconsistentAdministrativeOperatingSystemView m s := by
  apply accurate
  intro e _ view _ _ shown
  rw [unknown e] at shown
  contradiction

structure Assessment where
  administrative : Bool
  relevant : Bool
  os : Option String
  view : Option (Option String)

def Assessment.model (a : Assessment) : Model Unit Unit String :=
  ⟨fun _ => a.administrative = true,fun _ _ => a.relevant = true,fun _ _ => a.os,fun _ _ => a.view⟩

theorem Assessment.finding (a : Assessment) : InconsistentAdministrativeOperatingSystemView a.model () ↔
    a.administrative = true ∧ a.relevant = true ∧ ∃ id, a.os = some id ∧ ∃ shown, a.view = some shown ∧ shown ≠ some id := by
  constructor
  · rintro ⟨admin,_,id,shown,⟨relevant,existsInOS⟩,presented,wrong⟩
    exact ⟨admin,relevant,id,existsInOS,shown,presented,wrong⟩
  · rintro ⟨admin,relevant,id,existsInOS,shown,presented,wrong⟩
    exact ⟨admin,(),id,shown,⟨relevant,existsInOS⟩,presented,wrong⟩

def Assessment.differs (a : Assessment) : Bool :=
  match a.os, a.view with
  | some id, some shown => a.administrative && a.relevant && shown != some id
  | _, _ => false

theorem Assessment.checked (a : Assessment) : InconsistentAdministrativeOperatingSystemView a.model () ↔ a.differs = true := by
  rw [a.finding]
  cases a with
  | mk admin relevant os view =>
      cases os <;> cases view <;> simp [Assessment.differs,and_assoc]

/-- A discrepancy in a displayed OS inventory may also involve independently
maintained local copies required to agree. A direct projection can misidentify a
resource without requiring the application to maintain such a copy. -/
structure Copies (Snapshot Entity Identity : Type) where
  independent : Snapshot → Prop
  required : Snapshot → Entity → Prop
  primary : Snapshot → Entity → Option Identity
  replica : Snapshot → Entity → Option Identity

def Copies.disagree (c : Copies S E I) (s : S) : Prop :=
  c.independent s ∧ ∃ e, c.required s e ∧ c.primary s e ≠ c.replica s e

def Copies.comparison (c : Copies S E I) (s : S) : SharedState.Comparison Unit Bool E (Option I) :=
  SharedState.pair (fun e => c.independent s ∧ c.required s e)
    (fun e => some (c.primary s e)) (fun e => some (c.replica s e))

theorem Copies.disagree_iff (c : Copies S E I) (s : S) :
    c.disagree s ↔ InconsistentSharedState (c.comparison s) () := by
  rw [Copies.comparison, SharedState.pair_iff]
  constructor
  · rintro ⟨independent, e, required, mismatch⟩
    exact ⟨e, _, _, ⟨independent, required⟩, rfl, rfl, mismatch⟩
  · rintro ⟨e, left, right, ⟨independent, required⟩, primary, replica, mismatch⟩
    exact ⟨independent, e, required, fun same =>
      mismatch ((Option.some.inj primary).symm.trans (same.trans (Option.some.inj replica)))⟩

theorem discrepancy_with_required_copies {m : Model S E I} {s} (c : Copies S E I)
    (wrong : InconsistentAdministrativeOperatingSystemView m s) (copies : c.independent s)
    (required : ∀ e, m.relevant s e → c.required s e)
    (system : ∀ e, c.primary s e = m.operatingSystem s e)
    (application : ∀ e shown, m.presented s e = some shown → c.replica s e = shown) : c.disagree s := by
  obtain ⟨_,e,id,shown,⟨relevant,actual⟩,presented,differs⟩ := wrong
  exact ⟨copies,e,required e relevant,fun equal => differs ((application e shown presented).symm.trans
    (equal.symm.trans ((system e).trans actual)))⟩

theorem single_projection_not_independent {c : Copies S E I} {s} (single : ¬ c.independent s) :
    ¬ c.disagree s := fun bad => single bad.1

end CWE.AdminInventory
