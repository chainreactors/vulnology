import Vulnology.CWE.XmlReferences
import Vulnology.CWE.ExternalReference
import Vulnology.CWE.FunctionalitySourceSphere

namespace CWE.XmlReferences

/-- The entity URI can come from the product itself. CWE-610 additionally
requires that the supplier of that same URI be externally controlled. -/
theorem entity_to_610 {m : Model R U D O} {r : R} (controls : R → U → Prop)
    (bad : ImproperRestrictionOfXMLExternalEntityReference m r)
    (origin : ∀ uri doc out, m.incorrectEntity r uri doc out → controls r uri) :
    ExternallyControlledReferenceToAnotherSphere ⟨m.names,controls⟩ r := by
  obtain ⟨_,scope,uri,doc,out,info⟩ := bad
  have controlled := origin uri doc out info
  obtain ⟨_,supplied,resolved,used,elsewhere,_,_⟩ := info
  exact ⟨uri,doc,scope,supplied,controlled,resolved,used,elsewhere⟩

theorem dtd_to_706 {m : Model R U D O} {r : R} (bad : ImproperControlOfDocumentTypeDefinition m r)
    (realized : ∀ uri doc, m.openDTD r uri doc →
      m.names.supplied r uri ∧ m.names.resolves r uri doc ∧ m.names.uses r uri doc) :
    IncorrectlyResolvedReference m.names r := by
  obtain ⟨_,scope,uri,doc,openRef⟩ := bad
  obtain ⟨supplied,resolved,used⟩ := realized uri doc openRef
  exact ⟨scope,uri,doc,supplied,resolved,used,openRef.2.2⟩

/-- The independently identified supplier and functionality must refer to
the admitted DTD itself. Accepting a reference alone incorporates nothing. -/
theorem dtd_to_829 {m : Model R U D O} {r : R} (supplier : R → D → S)
    (incorporated : R → U → D → Prop) (p : FunctionalityPolicy S D)
    (bad : ImproperControlOfDocumentTypeDefinition m r)
    (content : ∀ uri doc, m.openDTD r uri doc → incorporated r uri doc ∧
      p.executable doc ∧ p.intendedSource (supplier r doc) doc = some false) :
    ∃ uri doc, m.openDTD r uri doc ∧ InclusionOfFunctionalityFromUntrustedControlSphere
      ⟨supplier r doc,doc,incorporated r uri doc⟩ p := by
  obtain ⟨_,_,uri,doc,witness⟩ := bad
  exact ⟨uri,doc,witness,content uri doc witness⟩

end CWE.XmlReferences
