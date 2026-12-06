import Vulnology.CWE.ReferenceChoice
import Vulnology.CWE.FileOperandControl

namespace CWE.FileOperandControl

abbrev subject (m : FileOperandControl A C R) := EffectiveChoice.asReference m.reference m.user m.canSupply m.operand

theorem another_sphere {m : FileOperandControl A C R}
    {u a b n x} (control : m.ControlAt u a b) (selected : m.operand b = some n)
    (supplied : m.reference.supplied b n) (resolved : m.reference.resolves b n x)
    (used : m.reference.uses b n x) (outside : ¬ m.reference.intended b x) :
    ExternalControlOfFileNameOrPath m ∧ ExternallyControlledReferenceToAnotherSphere m.subject b :=
  ⟨⟨u,a,b,control⟩, EffectiveChoice.used_outside control.1 control.2 (m.used b n selected).1
    selected supplied resolved used outside⟩

theorem contained_files {m : FileOperandControl A C R} (control : ExternalControlOfFileNameOrPath m)
    (inside : ∀ c n x, m.reference.uses c n x → m.reference.intended c x) :
    ExternalControlOfFileNameOrPath m ∧ ∀ c, ¬ ExternallyControlledReferenceToAnotherSphere m.subject c :=
  ⟨control,fun c => ControlledReference.contained _ c (inside c)⟩

end CWE.FileOperandControl
