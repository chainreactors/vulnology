import Vulnology.CWE.UnquotedPathExposure

namespace VulnologyTests.Proofs.UnquotedPathExposure

theorem case_428_to_668 : (
open CWE CWE.SearchPathSyntax in ∀ {L O C S A R B : Type} [DecidableEq L] {s : SearchOrder O C L} {o c fields} {p : ControlSphereExposure O S A R B} {selected : O → Option (L × R)} (ancestor : L → L → Prop), UnquotedSearchPathOrElement s o c fields → (∀ f ∈ fields, f.split → ∃ l ∈ f.effective, ancestor l f.intended ∧ ∃ r g a b, selected o = some (l,r) ∧ p.provided o g a r b ∧ p.intended o g a r b = some false) → ExposureOfResourceToWrongSphere (delivery p selected) o
) :=
by intro L O C S A R B dec s o c fields p selected ancestor bad served; exact CWE.SearchPathSyntax.to_exposure ancestor bad served

end VulnologyTests.Proofs.UnquotedPathExposure
