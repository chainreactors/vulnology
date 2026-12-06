import VulnologyExamples.XmlReferenceExamples

namespace VulnologyTests.Proofs.XmlReferenceExamples

theorem case_611_same_incorporated_source : (
open CWE CWE.XmlReferences CWE.XmlReferences.Examples in embedded.entity ∧ ¬ embedded.dtd ∧ ¬ ({embedded with output := .completion}).entity ∧ ¬ ({embedded with used := some .approved}).entity ∧ ¬ ({embedded with output := .document .approved}).entity ∧ ¬ ({embedded with intended := [.other]}).entity ∧ ¬ ({embedded with appropriate := true}).entity
) :=
CWE.XmlReferences.Examples.entity_inputs

theorem case_827_admission_without_output : (
open CWE CWE.XmlReferences CWE.XmlReferences.Examples in possible.dtd ∧ ¬ possible.entity ∧ ¬ ({possible with dtdAdmission := none}).dtd ∧ ¬ ({possible with intended := [.other]}).dtd
) :=
CWE.XmlReferences.Examples.dtd_inputs

theorem case_611_product_controlled_uri : (
open CWE CWE.XmlReferences CWE.XmlReferences.Examples in embedded.entity ∧ ¬ ExternallyControlledReferenceToAnotherSphere (⟨embedded.model.names,fun _ _ => False⟩ : ControlledReference Unit Unit Target) ()
) :=
CWE.XmlReferences.Examples.controlled_uri_boundary

theorem case_827_without_use : (
open CWE CWE.XmlReferences CWE.XmlReferences.Examples in possible.dtd ∧ ¬ IncorrectlyResolvedReference possible.model.names ()
) :=
CWE.XmlReferences.Examples.no_use_boundary

theorem case_827_without_functionality : (
open CWE CWE.XmlReferences CWE.XmlReferences.Examples in possible.dtd ∧ ¬ InclusionOfFunctionalityFromUntrustedControlSphere (⟨(),Target.other,False⟩ : ComponentInclusion Unit Target) policy
) :=
CWE.XmlReferences.Examples.no_incorporation_boundary

theorem case_827_no_effects_or_recursion : (
open CWE CWE.XmlReferences CWE.XmlReferences.Examples in possible.dtd ∧ (∀ k, ¬ subsequent possible.model () (fun _ _ _ => False) k) ∧ ¬ ImproperRestrictionOfRecursiveEntityReferences bounded ()
) :=
CWE.XmlReferences.Examples.no_effect_or_recursion

theorem case_611_client_without_forwarding : (
open CWE CWE.XmlReferences CWE.XmlReferences.Examples in embedded.entity ∧ (∀ msg dest, ¬ client.forwarded () msg dest) ∧ ¬ UnintendedProxyOrIntermediary client ()
) :=
CWE.XmlReferences.Examples.no_forwarding

end VulnologyTests.Proofs.XmlReferenceExamples
