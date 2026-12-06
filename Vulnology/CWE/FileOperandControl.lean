import Vulnology.CWE.EffectiveChoice
import Vulnology.Mod.ReferenceResolution

namespace CWE

/-- One filesystem call site in a fixed product and filesystem context. The
operand is the path actually submitted at that call; its use is bound to the
same request, name and observed resource. A choice with no call has no operand. -/
structure FileOperandControl (Actor Choice Resource : Type) where
  reference : ReferenceResolution Choice String Resource
  user : Actor → Prop
  canSupply : Actor → Choice → Prop
  operand : Choice → Option String
  used : ∀ c path, operand c = some path → reference.inScope c ∧ ∃ r, reference.uses c path r

abbrev FileOperandControl.ControlAt (m : FileOperandControl A C R) (u : A) (a b : C) : Prop :=
  m.user u ∧ EffectiveChoice.Changes (m.canSupply u) m.operand a b

def ExternalControlOfFileNameOrPath (m : FileOperandControl A C R) : Prop := ∃ u a b, m.ControlAt u a b

theorem FileOperandControl.different_used_paths (m : FileOperandControl A C R) (u : A) (a b : C)
    (control : m.ControlAt u a b) :
    ∃ p q x y, p ≠ q ∧ m.reference.uses a p x ∧ m.reference.uses b q y := by
  obtain ⟨_, _, _, p, q, hp, hq, ne⟩ := control
  obtain ⟨x, hx⟩ := (m.used a p hp).2
  obtain ⟨y, hy⟩ := (m.used b q hq).2
  exact ⟨p, q, x, y, ne, hx, hy⟩

theorem FileOperandControl.selection_without_use (m : FileOperandControl A C R)
    (noUse : ∀ c p r, ¬ m.reference.uses c p r) : ¬ ExternalControlOfFileNameOrPath m := by
  rintro ⟨u, a, b, control⟩
  obtain ⟨p, _, x, _, _, hx, _⟩ := m.different_used_paths u a b control
  exact noUse a p x hx

end CWE
