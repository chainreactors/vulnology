import Vulnology.CWE.XmlReferences

namespace VulnologyTests.Proofs.XmlReferences

theorem case_611_observed_document : (
open CWE CWE.XmlReferences in ∀ e : Observation, e.entity ↔ e.entityURI = true ∧ e.supplied = true ∧ e.resolution.any (fun doc => e.used == some doc && !e.intended.contains doc && e.output == .document doc && !e.appropriate) = true
) :=
CWE.XmlReferences.Observation.entity_iff

theorem case_827_admissible_outside_reference : (
open CWE CWE.XmlReferences in ∀ e : Observation, e.dtd ↔ e.dtdReference = true ∧ e.dtdAdmission.any (fun target => !e.intended.contains target) = true
) :=
CWE.XmlReferences.Observation.dtd_iff

end VulnologyTests.Proofs.XmlReferences
