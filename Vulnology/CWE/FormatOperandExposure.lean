import Vulnology.CWE.FormatOperand
import Vulnology.CWE.ControlSphereModel

namespace CWE.FormatOperand

variable {Q F A E R S G Actor Res B : Type}

/-- Restrict provision to capabilities the product afforded through this actual
format operand. A source on the other side of a boundary is not a recipient. -/
def provision (m : FormatOperand Q F A E R S) (policy : ControlSphereExposure Q G Actor Res B)
    (through : Q → Binding F A S → G → Actor → Res → B → Prop) : ControlSphereExposure Q G Actor Res B where
  provided q g a r b := policy.provided q g a r b ∧ ∃ operand, m.used q operand ∧
    m.external q operand.source ∧ through q operand g a r b
  intended := policy.intended

theorem to_exposure {m : FormatOperand Q F A E R S} {q} {policy : ControlSphereExposure Q G Actor Res B}
    {through : Q → Binding F A S → G → Actor → Res → B → Prop} (bad : UseOfExternallyControlledFormatString m q)
    (delivered : ∀ operand, m.used q operand → m.external q operand.source → ∃ g a r b,
      through q operand g a r b ∧ policy.provided q g a r b ∧ policy.intended q g a r b = some false) :
    ExposureOfResourceToWrongSphere (m.provision policy through) q := by
  obtain ⟨operand,used,external⟩ := bad
  obtain ⟨g,a,r,b,afforded,provided,denied⟩ := delivered operand used external
  exact ⟨g,a,r,b,⟨provided,operand,used,external,afforded⟩,denied⟩

theorem approved_presentation (m : FormatOperand Q F A E R S) (q : Q)
    (policy : ControlSphereExposure Q G Actor Res B) (through : Q → Binding F A S → G → Actor → Res → B → Prop)
    (approved : ∀ g a r b, policy.provided q g a r b → policy.intended q g a r b = some true) :
    ¬ ExposureOfResourceToWrongSphere (m.provision policy through) q :=
  approved_actual_provision_excludes_668 (fun g a r b h => approved g a r b h.1)

end CWE.FormatOperand
