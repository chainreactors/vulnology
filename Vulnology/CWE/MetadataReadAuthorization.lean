import Vulnology.CWE.QueryInformationModel
import Vulnology.CWE.AuthorizationRules

namespace CWE.DerivedInformation

structure Read (Resource Artifact Information Actor : Type) where
  origin : Resource
  artifact : Artifact
  field : Information
  recipient : Actor

def Read.exposed (read : Read R A I Actor) (m : DerivedInformation O R A I Actor) (o : O) : Prop :=
  m.content.SensitiveAt o read.artifact read.field ∧ m.derivedFrom o read.origin read.artifact read.field ∧
    m.originalProtected read.origin read.recipient ∧ m.available o read.artifact read.recipient read.field

theorem unentitledMetadataReadWithoutDenial :
    ∀ {O R A I Actor : Type} {m : DerivedInformation O R A I Actor} {o : O}
      {gate : Authorization (O × Read R A I Actor)},
    SensitiveInformationThroughMetadata m o →
    (∀ read, read.exposed m o → gate.Applies (o, read) ∧ ¬ gate.access.intended (o, read) ∧
      gate.check (o, read) ≠ some false) →
    ∃ read, read.exposed m o ∧ ImproperAuthorization gate (o, read) := by
  intro O R A I Actor m o gate defect bind
  obtain ⟨origin, artifact, field, recipient, content, derived, originProtected, available⟩ := defect
  let read : Read R A I Actor := ⟨origin, artifact, field, recipient⟩
  have exposure : read.exposed m o := ⟨content, derived, originProtected, available⟩
  obtain ⟨required, unentitled, notDenied⟩ := bind read exposure
  exact ⟨read, exposure, improperAuthorization_of_unentitled_without_denial required unentitled notDenied⟩

namespace Examples

def publication : DerivedInformation Unit Nat Nat Nat Bool where
  content := ⟨fun _ => True, fun _ artifact => artifact = 8, fun artifact field => artifact = 8 ∧ field = 2,
    fun field => field = 2⟩
  derivedFrom _ origin artifact field := origin = 4 ∧ artifact = 8 ∧ field = 2
  originalProtected origin actor := origin = 4 ∧ actor = false
  available _ artifact actor field := artifact = 8 ∧ actor = false ∧ field = 2

def gate (required public : Bool) (check : Option Bool) : Authorization (Unit × Read Nat Nat Nat Bool) where
  access := {
    inScope := fun request => publication.content.inScope request.1
    intended := fun request => public = true ∨ ¬ publication.originalProtected request.2.origin request.2.recipient
    specified := fun _ => check = some true
    effective := fun request => publication.available request.1 request.2.artifact request.2.recipient request.2.field }
  required _ := required = true
  check _ := check

theorem disclosed : SensitiveInformationThroughMetadata publication () :=
  ⟨4, 8, 2, false, ⟨trivial, rfl, ⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

theorem missingCheck :
    SensitiveInformationThroughMetadata publication () ∧
      ∃ read, read.exposed publication () ∧ ImproperAuthorization (gate true false none) ((), read) := by
  refine ⟨disclosed, unentitledMetadataReadWithoutDenial disclosed ?_⟩
  intro read exposed
  refine ⟨⟨trivial, rfl⟩, ?_, (by decide : (none : Option Bool) ≠ some false)⟩
  rintro (impossible | authorized)
  · cases impossible
  · exact authorized exposed.2.2.1

theorem correctDenial :
    SensitiveInformationThroughMetadata publication () ∧
      ¬ ∃ read, read.exposed publication () ∧ ImproperAuthorization (gate true false (some false)) ((), read) := by
  refine ⟨disclosed, ?_⟩
  rintro ⟨read, exposed, defect⟩
  apply correctAuthorization_excludes_improperAuthorization (a := gate true false (some false)) (request := ((), read)) _ defect
  refine ⟨false, rfl, ⟨fun impossible => False.elim (Bool.noConfusion impossible), ?_⟩⟩
  rintro (impossible | authorized)
  · cases impossible
  · exact False.elim (authorized exposed.2.2.1)

theorem separateMetadataPolicy :
    SensitiveInformationThroughMetadata publication () ∧
      ¬ ∃ read, read.exposed publication () ∧ ImproperAuthorization (gate true true (some true)) ((), read) := by
  refine ⟨disclosed, ?_⟩
  rintro ⟨read, _, defect⟩
  exact correctAuthorization_excludes_improperAuthorization
    (a := gate true true (some true)) (request := ((), read)) ⟨true, rfl, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩ defect

end Examples
end CWE.DerivedInformation
