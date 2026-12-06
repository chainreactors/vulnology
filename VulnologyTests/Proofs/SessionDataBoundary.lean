import Vulnology.CWE.SessionDataBoundary

namespace VulnologyTests.Proofs.SessionDataBoundary

theorem case_488_same_session : (
open CWE CWE.SessionDataBoundary in ∀ {O S D : Type} (m : SessionDataBoundary O S D) o, (∀ a b d, m.selected o a b d → a = b) → ¬ ExposureOfDataElementToWrongSession m o
) :=
@CWE.SessionDataBoundary.same_session_excludes

end VulnologyTests.Proofs.SessionDataBoundary
