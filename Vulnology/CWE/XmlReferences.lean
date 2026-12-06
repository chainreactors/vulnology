import Vulnology.Mod.ReferenceResolution

namespace CWE.XmlReferences

/-- The reference belongs to the document processed at this occurrence.
The DTD admission relation is a capability. Entity embedding binds an actual
output to the document obtained from the same URI. -/
structure Model (Run URI Document Output : Type) where
  names : ReferenceResolution Run URI Document
  xml : Run → Prop
  dtdReference : Run → URI → Prop
  permitsDTD : Run → URI → Document → Prop
  entityURI : Run → URI → Prop
  embeds : Run → URI → Document → Output → Prop
  appropriate : Run → Document → Output → Prop

def Model.openDTD (m : Model R U D O) (r : R) (uri : U) (doc : D) :=
  m.dtdReference r uri ∧ m.permitsDTD r uri doc ∧ ¬ m.names.intended r doc

def Model.incorrectEntity (m : Model R U D O) (r : R) (uri : U) (doc : D) (out : O) :=
  m.entityURI r uri ∧ m.names.supplied r uri ∧ m.names.resolves r uri doc ∧ m.names.uses r uri doc ∧
  ¬ m.names.intended r doc ∧ m.embeds r uri doc out ∧ ¬ m.appropriate r doc out

end CWE.XmlReferences

namespace CWE

def ImproperControlOfDocumentTypeDefinition (m : XmlReferences.Model R U D O) (r : R) :=
  m.xml r ∧ m.names.inScope r ∧ ∃ uri doc, m.openDTD r uri doc

def ImproperRestrictionOfXMLExternalEntityReference (m : XmlReferences.Model R U D O) (r : R) :=
  m.xml r ∧ m.names.inScope r ∧ ∃ uri doc out, m.incorrectEntity r uri doc out

namespace XmlReferences

inductive Target where | approved | other deriving DecidableEq
inductive Output where | denied | completion | document (source : Target) deriving DecidableEq

/-- One URI occurrence and one chosen product output boundary. A completion
token has no source document. Independent fields retain the resolved and used
origins even when no document was incorporated in the output. -/
structure Observation where
  dtdReference : Bool
  dtdAdmission : Option Target
  entityURI : Bool
  supplied : Bool
  resolution : Option Target
  used : Option Target
  output : Output
  appropriate : Bool
  intended : List Target

def Observation.model (e : Observation) : Model Unit Unit Target Output where
  names := ⟨fun _ => True, fun _ _ => e.supplied = true, fun _ _ doc => e.resolution = some doc,
    fun _ doc => doc ∈ e.intended, fun _ _ doc => e.used = some doc⟩
  xml _ := True
  dtdReference _ _ := e.dtdReference = true
  permitsDTD _ _ doc := e.dtdAdmission = some doc
  entityURI _ _ := e.entityURI = true
  embeds _ _ doc out := e.output = out ∧ out = .document doc
  appropriate _ _ _ := e.appropriate = true

def Observation.dtd (e : Observation) := ImproperControlOfDocumentTypeDefinition e.model ()
def Observation.entity (e : Observation) := ImproperRestrictionOfXMLExternalEntityReference e.model ()

theorem Observation.dtd_iff (e : Observation) : e.dtd ↔ e.dtdReference = true ∧
    e.dtdAdmission.any (fun target => !e.intended.contains target) = true := by
  cases a : e.dtdAdmission <;> simp [dtd,ImproperControlOfDocumentTypeDefinition,Model.openDTD,model,a]

theorem Observation.entity_iff (e : Observation) : e.entity ↔ e.entityURI = true ∧ e.supplied = true ∧
    e.resolution.any (fun doc => e.used == some doc && !e.intended.contains doc &&
      e.output == .document doc && !e.appropriate) = true := by
  cases found : e.resolution <;>
    simp [entity,ImproperRestrictionOfXMLExternalEntityReference,Model.incorrectEntity,model,found,and_assoc]

instance (e : Observation) : Decidable e.dtd := decidable_of_iff _ e.dtd_iff.symm
instance (e : Observation) : Decidable e.entity := decidable_of_iff _ e.entity_iff.symm

end XmlReferences
end CWE
