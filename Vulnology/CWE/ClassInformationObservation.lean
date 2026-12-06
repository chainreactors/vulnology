import Vulnology.CWE.ClassInformation
import Vulnology.CWE.StoredMembers

namespace CWE.ClassInformation

/-- The classification attaches to a resolved field identity, independently
of its printed sample value. Stream membership is a separate declaration fact. -/
structure Item where
  field : StoredMembers.Member
  sensitive : Bool
  deriving DecidableEq

structure Observation where
  cloneable : Bool
  serializable : Bool
  denial : Option Bool
  fields : List Item

private def instanceFields : StoredMembers.Policy := ⟨false,.instanceFields,.initialValue⟩

def Observation.model (e : Observation) : ClassInformation Unit Unit Item where
  content := ⟨fun _ => True,fun _ _ => True,fun _ i => i ∈ e.fields ∧ instanceFields.includes i.field = true,
    fun i => i.sensitive = true⟩
  cloneable _ := e.cloneable = true
  serializable _ := e.serializable = true
  explicitlyDeniesSerialization _ := e.denial

def Observation.sensitive (e : Observation) := e.fields.any (fun i => instanceFields.includes i.field && i.sensitive)

theorem Observation.sensitive_iff (e : Observation) : e.sensitive = true ↔ e.model.containsSensitive () () := by
  simp [sensitive,model,containsSensitive,InformationContent.SensitiveAt,List.any_eq_true,and_assoc]

def Observation.finding (k : Transfer) (e : Observation) := e.model.condition k () ()

theorem Observation.correct (k : Transfer) (e : Observation) :
    ((match k with | .cloning => e.cloneable | .serialization => e.serializable && e.denial == some false) && e.sensitive) = true ↔
      e.finding k := by
  cases k <;> simp [finding,condition,admits,model,e.sensitive_iff,and_assoc]

instance (k : Transfer) (e : Observation) : Decidable (e.finding k) := decidable_of_iff _ (e.correct k)

def Observation.sensitiveStreamField (e : Observation) : Bool :=
  e.fields.any (fun i => i.field.streamField && i.sensitive)

end CWE.ClassInformation
