import Vulnology.CWE.XmlReferenceParents

namespace VulnologyTests.Proofs.XmlReferenceParents

theorem case_611_to_610 : (
open CWE CWE.XmlReferences in ∀ {R U D O : Type} {m : Model R U D O} {r : R} (controls : R → U → Prop), ImproperRestrictionOfXMLExternalEntityReference m r → (∀ uri doc out, m.incorrectEntity r uri doc out → controls r uri) → ExternallyControlledReferenceToAnotherSphere ⟨m.names,controls⟩ r
) :=
@CWE.XmlReferences.entity_to_610

theorem case_827_to_706 : (
open CWE CWE.XmlReferences in ∀ {R U D O : Type} {m : Model R U D O} {r : R}, ImproperControlOfDocumentTypeDefinition m r → (∀ uri doc, m.openDTD r uri doc → m.names.supplied r uri ∧ m.names.resolves r uri doc ∧ m.names.uses r uri doc) → IncorrectlyResolvedReference m.names r
) :=
@CWE.XmlReferences.dtd_to_706

theorem case_827_to_829 : (
open CWE CWE.XmlReferences in ∀ {R U D O S : Type} {m : Model R U D O} {r : R} (supplier : R → D → S) (incorporated : R → U → D → Prop) (p : FunctionalityPolicy S D), ImproperControlOfDocumentTypeDefinition m r → (∀ uri doc, m.openDTD r uri doc → incorporated r uri doc ∧ p.executable doc ∧ p.intendedSource (supplier r doc) doc = some false) → ∃ uri doc, m.openDTD r uri doc ∧ InclusionOfFunctionalityFromUntrustedControlSphere ⟨supplier r doc,doc,incorporated r uri doc⟩ p
) :=
by intro R U D O S m r supplier incorporated p bad content; exact CWE.XmlReferences.dtd_to_829 supplier incorporated p bad content

end VulnologyTests.Proofs.XmlReferenceParents
