import Vulnology.CWE.FileInformation

namespace CWE.WSDL

inductive MetadataKind where
  | service | port | address | operation | inputPart | inputType | outputPart | outputType | documentation
  deriving DecidableEq, Repr

/-- The descriptor, field, audience and operation context are independent.
Sensitivity and permission come from the file-information policy; a readable
descriptor can describe an operation that the same audience cannot invoke. -/
structure Contract (Run Doc Data Actor Operation : Type) where
  files : FileInformation Run Doc Data Actor
  wsdl : Doc → Prop
  describes : Doc → Data → MetadataKind → Prop
  readable : Run → Doc → Actor → Data → Prop
  implements : Doc → Operation → Prop
  callable : Run → Actor → Operation → Prop

variable {R D F A O : Type}

def _root_.CWE.ExposureOfWSDLFileContainingSensitiveInformation (m : Contract R D F A O)
    (r : R) (doc : D) (field : F) (actor : A) (kind : MetadataKind) : Prop :=
  m.wsdl doc ∧ m.describes doc field kind ∧ m.files.content.SensitiveAt r doc field ∧
    m.readable r doc actor field ∧ m.files.informationAuthorization actor field = some false

theorem permitted_field {m : Contract R D F A O} {r d f a k}
    (permitted : m.files.informationAuthorization a f = some true) :
    ¬ ExposureOfWSDLFileContainingSensitiveInformation m r d f a k := by
  rintro ⟨_,_,_,_,denied⟩
  rw [permitted] at denied
  cases denied

theorem missing_decision {m : Contract R D F A O} {r d f a k}
    (unknown : m.files.informationAuthorization a f = none) :
    ¬ ExposureOfWSDLFileContainingSensitiveInformation m r d f a k := by
  rintro ⟨_,_,_,_,denied⟩
  rw [unknown] at denied
  cases denied

theorem inaccessible_field {m : Contract R D F A O} {r d f a k} (blocked : ¬ m.readable r d a f) :
    ¬ ExposureOfWSDLFileContainingSensitiveInformation m r d f a k := fun h => blocked h.2.2.2.1

theorem public_field {m : Contract R D F A O} {r d f a k} (publicInfo : ¬ m.files.content.sensitive f) :
    ¬ ExposureOfWSDLFileContainingSensitiveInformation m r d f a k := fun h => publicInfo h.2.2.1.2.2.2

theorem descriptor_to_538 {m : Contract R D F A O} {r d f a k}
    (bad : ExposureOfWSDLFileContainingSensitiveInformation m r d f a k) (placed : m.files.placed r d)
    (fileAccess : m.readable r d a f → m.files.accessible r d a)
    (admittedFile : m.files.containerAuthorization a d = some true) :
    SensitiveInformationInAccessibleFile m.files r :=
  ⟨d,f,a,bad.2.2.1,placed,fileAccess bad.2.2.2.1,admittedFile,bad.2.2.2.2⟩

theorem descriptor_without_538 {m : Contract R D F A O} {r d f a k}
    (bad : ExposureOfWSDLFileContainingSensitiveInformation m r d f a k)
    (generated : ∀ file, ¬ m.files.placed r file) :
    ExposureOfWSDLFileContainingSensitiveInformation m r d f a k ∧ ¬ SensitiveInformationInAccessibleFile m.files r :=
  ⟨bad,fun ⟨artifact,_,_,_,placed,_⟩ => generated artifact placed⟩

def Contract.OperationAvailable (m : Contract R D F A O) (r : R) (d : D) (a : A) (o : O) : Prop :=
  m.implements d o ∧ m.callable r a o

theorem documentation_only {m : Contract R D F A O} {r d f a k o}
    (bad : ExposureOfWSDLFileContainingSensitiveInformation m r d f a k) (noCall : ¬ m.callable r a o) :
    ExposureOfWSDLFileContainingSensitiveInformation m r d f a k ∧ ¬ m.OperationAvailable r d a o :=
  ⟨bad, fun available => noCall available.2⟩

def observed (kind : MetadataKind) (read sensitive : Bool) (permitted : Option Bool) : Contract Unit Unit Unit Unit Unit :=
  let content : InformationContent Unit Unit Unit := ⟨fun _ => True,fun _ _ => True,fun _ _ => True,
    fun _ => sensitive = true⟩
  ⟨⟨content,fun _ _ => True,fun _ _ _ => read = true,fun _ _ => none,fun _ _ => permitted,
     fun _ _ _ _ => read = true⟩,fun _ => True,fun _ _ k => k = kind,fun _ _ _ _ => read = true,
     fun _ _ => False,fun _ _ _ => False⟩

theorem observed_decision (k : MetadataKind) (read sensitive : Bool) (approval : Option Bool) :
    ExposureOfWSDLFileContainingSensitiveInformation (observed k read sensitive approval) () () () () k ↔
      sensitive = true ∧ read = true ∧ approval = some false := by
  simp [ExposureOfWSDLFileContainingSensitiveInformation,observed,InformationContent.SensitiveAt]

end CWE.WSDL
