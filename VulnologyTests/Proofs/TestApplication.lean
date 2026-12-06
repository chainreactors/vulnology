import Vulnology.CWE.TestApplication

namespace VulnologyTests.Proofs.TestApplication

theorem case_531_access_purpose_and_members : (
open CWE CWE.TestApplication in (Observation.mk true true true false).meaning ∧ (Observation.mk true true false true).meaning ∧ ¬ (Observation.mk true false true true).meaning ∧ ¬ (Observation.mk false true true true).meaning ∧ ¬ (Observation.mk true true false false).meaning
) :=
CWE.TestApplication.independent_inputs

end VulnologyTests.Proofs.TestApplication
