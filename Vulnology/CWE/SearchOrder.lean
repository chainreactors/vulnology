import Vulnology.CWE.EffectiveChoice

namespace CWE

/-- One lookup of a particular name. Resolution order includes any implicit
locations after platform-specific normalization. None means no search. -/
structure SearchOrder (Occurrence Choice Location : Type) where
  path : Occurrence → Choice → Option (List Location)

structure SearchPathAuthority (Occurrence Actor Choice : Type) where
  external : Occurrence → Actor → Prop
  canSupply : Occurrence → Actor → Choice → Prop

def SearchOrder.changed (m : SearchOrder O C L) (a : SearchPathAuthority O A C)
    (o : O) (actor : A) (before after : C) : Prop :=
  EffectiveChoice.Changes (a.canSupply o actor) (m.path o) before after

/-- The possible selection fixes the queried name, order and environment;
a later location shadowed in every feasible execution cannot supply a result. -/
structure SearchTarget (Occurrence Choice Location Resource : Type) where
  critical : Occurrence → Prop
  canSelect : Occurrence → Choice → Location → Resource → Prop
  outsideProduct : Occurrence → Location → Resource → Prop

def UntrustedSearchPath (m : SearchOrder O C L) (a : SearchPathAuthority O A C)
    (t : SearchTarget O C L R) (o : O) : Prop :=
  t.critical o ∧ ∃ actor before after path loc resource,
    a.external o actor ∧ m.changed a o actor before after ∧ m.path o after = some path ∧
    loc ∈ path ∧ t.canSelect o after loc resource ∧ t.outsideProduct o loc resource

/-- Governance refers to the search sequence. Effective control and intended
authority refer to the contents of one element of that sequence. -/
structure SearchElementAuthority (Occurrence Actor Location : Type) where
  governed : Occurrence → List Location → Prop
  controls : Occurrence → Actor → Location → Prop
  intended : Occurrence → Actor → Location → Option Bool

def UncontrolledSearchPathElement (m : SearchOrder O C L) (a : SearchElementAuthority O A L) (o : O) : Prop :=
  ∃ choice path, m.path o choice = some path ∧ a.governed o path ∧
    ∃ loc ∈ path, ∃ actor, a.controls o actor loc ∧ a.intended o actor loc = some false

theorem SearchOrder.fixed_excludes_external {m : SearchOrder O C L} {o : O} (path : List L)
    (fixed : ∀ c p, m.path o c = some p → p = path) (a : SearchPathAuthority O A C) (t : SearchTarget O C L R) :
    ¬ UntrustedSearchPath m a t o := by
  rintro ⟨_, _, x, y, _, _, _, _, ⟨_, _, p, q, hp, hq, different⟩, _⟩
  exact different ((fixed x p hp).trans (fixed y q hq).symm)

theorem SearchOrder.contained {m : SearchOrder O C L} {a : SearchPathAuthority O A C}
    {t : SearchTarget O C L R} {o : O}
    (inside : ∀ c l r, t.canSelect o c l r → ¬ t.outsideProduct o l r) : ¬ UntrustedSearchPath m a t o := by
  rintro ⟨_, _, _, c, _, l, r, _, _, _, _, selected, outside⟩
  exact inside c l r selected outside

theorem SearchElementAuthority.authorized {m : SearchOrder O C L} {a : SearchElementAuthority O A L} {o : O}
    (permitted : ∀ actor loc, a.controls o actor loc → a.intended o actor loc ≠ some false) :
    ¬ UncontrolledSearchPathElement m a o := by
  rintro ⟨_, _, _, _, loc, _, actor, control, denied⟩
  exact permitted actor loc control denied

end CWE
