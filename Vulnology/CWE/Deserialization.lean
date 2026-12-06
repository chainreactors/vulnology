import Vulnology.CWE.DataOriginItems
import Vulnology.CWE.DynamicallyManagedResource
import Vulnology.CWE.ObjectAttributeUpdate
import Vulnology.CWE.Decision
import Vulnology.Theories.CheckedInput

namespace CWE.Deserialization

/-- The admissible inputs, origin assessment and validity policy refer to the
same decoding boundary. A refused input has no published result. -/
structure Model (Boundary Wire Origin Value : Type) where
  trusted : Boundary → Origin → Bool
  admissible : Boundary → DataOrigin.Item Wire Origin → Prop
  decode : Boundary → Wire → Option Value
  valid : Boundary → Value → Prop

def Model.ensures {B W O V : Type} (m : Model B W O V) (b : B) (origin : O) : Prop :=
  ∀ wire v, m.admissible b ⟨wire, origin⟩ → m.decode b wire = some v → m.valid b v

end CWE.Deserialization
namespace CWE

def DeserializationOfUntrustedData {B W O V : Type} (m : Deserialization.Model B W O V)
    (b : B) (item : DataOrigin.Item W O) : Prop :=
  m.trusted b item.origin = false ∧ m.admissible b item ∧
  (∃ result, m.decode b item.field = some result) ∧ ¬ m.ensures b item.origin

namespace Deserialization

theorem Model.insufficient_iff {B W O V : Type} (m : Model B W O V) (b : B) (origin : O) :
    ¬ m.ensures b origin ↔ ∃ wire value, m.admissible b ⟨wire, origin⟩ ∧
      m.decode b wire = some value ∧ ¬ m.valid b value := by
  classical
  simp [Model.ensures]

theorem Model.ensured_by_gate {B W O V : Type} (m : Model B W O V) (b : B) (origin : O)
    (check : W → V → Option Bool)
    (gate : ∀ w v, m.admissible b ⟨w, origin⟩ → m.decode b w = some v → check w v = some true)
    (sound : ∀ w v, m.admissible b ⟨w, origin⟩ → Decision.Sound (m.valid b v) (check w v)) :
    m.ensures b origin :=
  fun w v input accepted => Decision.sound_accepted_implies_property (sound w v input) (gate w v input accepted)

theorem to_913 {B W O V R : Type} {m : Model B W O V} {b : B} {item : DataOrigin.Item W O}
    {access : CodeResourceAccess R} {managed : R → Prop} {resource : V → R}
    (bad : DeserializationOfUntrustedData m b item)
    (linked : ∀ v, m.decode b item.field = some v → managed (resource v) ∧ access.unrestricted (resource v)) :
    ∃ v, m.decode b item.field = some v ∧ ImproperControlOfDynamicallyManagedCodeResources access managed (resource v) := by
  obtain ⟨v, decoded⟩ := bad.2.2.1
  exact ⟨v, decoded, linked v decoded⟩

inductive Error where | unknownOrigin
  deriving DecidableEq

/-- Missing origin assurance cannot be converted to either a trusted or
untrusted verdict. `ensured` must separately be proved for the decoder. -/
def assess {V : Type} (trust : Option Bool) (result : Option V) (ensured : Bool) : Except Error Bool :=
  (CheckedInput.require .unknownOrigin trust).map fun known => !known && result.isSome && !ensured

theorem assess_iff {B W O V : Type} (m : Model B W O V) (b : B) (item : DataOrigin.Item W O)
    (admitted : m.admissible b item) (ensured : Bool) (verified : ensured = true ↔ m.ensures b item.origin) :
    assess (some (m.trusted b item.origin)) (m.decode b item.field) ensured = .ok true ↔
      DeserializationOfUntrustedData m b item := by
  cases result : m.decode b item.field <;> cases trust : m.trusted b item.origin <;> cases ensured <;>
    simp_all [assess, CheckedInput.require, Except.map, DeserializationOfUntrustedData]

def exampleModel : Model Unit Bool Bool Bool where
  trusted _ origin := origin
  admissible _ _ := True
  decode _ wire := some wire
  valid _ value := value

theorem accepted_ordinary : DeserializationOfUntrustedData exampleModel () ⟨true, false⟩ ∧
    exampleModel.valid () true := by
  refine ⟨⟨rfl, trivial, ⟨true, rfl⟩, ?_⟩, rfl⟩
  intro guaranteed
  exact Bool.noConfusion (guaranteed false false trivial rfl)

def confined : CodeResourceAccess Unit :=
  let authorized : AccessControl Unit := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩
  ⟨authorized, authorized⟩

theorem without_913 : DeserializationOfUntrustedData exampleModel () ⟨true, false⟩ ∧
    ¬ ImproperControlOfDynamicallyManagedCodeResources confined (fun _ => True) () :=
  ⟨accepted_ordinary.1, CodeResourceAccess.confined (fun _ => trivial) (fun _ => trivial)⟩

def fixedFields : AttributeUpdate Unit Unit Unit := ⟨True, fun _ _ => True, fun _ _ _ => True⟩

theorem without_915 : DeserializationOfUntrustedData exampleModel () ⟨true, false⟩ ∧
    ¬ ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes confined fixedFields () () :=
  ⟨accepted_ordinary.1, AttributeUpdate.single_field (fun _ _ _ _ => rfl)⟩

def manualUpdate : AttributeUpdate Unit Bool Unit := ⟨True, fun _ _ => True, fun _ _ _ => True⟩

def unapprovedWrite : CodeResourceAccess Unit :=
  { confined with write := ⟨fun _ => True, fun _ => False, fun _ => False, fun _ => True⟩ }

theorem update_without_decode :
    ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes unapprovedWrite manualUpdate () () ∧
    ¬ DeserializationOfUntrustedData {exampleModel with decode := fun _ _ => none} () ⟨true, false⟩ := by
  constructor
  · exact ⟨trivial, ⟨true, false, trivial, trivial, by decide, trivial⟩, trivial, id, trivial⟩
  · rintro ⟨_, _, ⟨v, impossible⟩, _⟩
    cases impossible

end Deserialization
end CWE
