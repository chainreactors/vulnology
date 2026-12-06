import Vulnology.CWE.UnquotedSearchPath
import Vulnology.CWE.ControlSphereModel

namespace CWE.SearchPathSyntax

/-- Specialize product provision to a resource actually returned from the
selected location. The independent behavior and actor policy stays intact. -/
def delivery (p : ControlSphereExposure O S A R B) (selected : O → Option (L × R)) :
    ControlSphereExposure O S A R B where
  provided o g a r b := (∃ l, selected o = some (l, r)) ∧ p.provided o g a r b
  intended := p.intended

theorem to_exposure [DecidableEq L] {s : SearchOrder O C L} {o c fields}
    {p : ControlSphereExposure O S A R B} {selected : O → Option (L × R)} (ancestor : L → L → Prop)
    (bad : UnquotedSearchPathOrElement s o c fields)
    (served : ∀ f ∈ fields, f.split → ∃ l ∈ f.effective, ancestor l f.intended ∧
      ∃ r g a b, selected o = some (l,r) ∧ p.provided o g a r b ∧ p.intended o g a r b = some false) :
    ExposureOfResourceToWrongSphere (delivery p selected) o := by
  obtain ⟨f, member, split⟩ := bad.2
  obtain ⟨l, _, _, r, g, a, b, hit, provided, denied⟩ := served f member split
  exact ⟨g, a, r, b, ⟨⟨l, hit⟩, provided⟩, denied⟩

theorem no_delivery {p : ControlSphereExposure O S A R B} {selected : O → Option (L × R)} {o}
    (absent : selected o = none) : ¬ ExposureOfResourceToWrongSphere (delivery p selected) o := by
  rintro ⟨_, _, _, _, ⟨⟨_, hit⟩, _⟩, _⟩
  exact Option.noConfusion (absent.symm.trans hit)

end CWE.SearchPathSyntax
