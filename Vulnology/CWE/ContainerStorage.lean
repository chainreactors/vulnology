import Vulnology.Theories.Material
import Vulnology.CWE.StoredMembers

namespace CWE.ContainerStorage

inductive Destination where | idle | memory | disk deriving DecidableEq, Lean.FromJson
inductive Scope where | session | application | other deriving DecidableEq

/-- Writability is determined for the original object under the selected
protocol. Session retention and a container's submission name the same object
and occurrence independently. -/
structure Model (Event Context Session Attribute Object : Type) where
  writable : Context → Object → Option Bool
  retained : Event → Context → Session → Attribute → Object → Prop
  submitted : Event → Context → Object → Destination → Prop

end CWE.ContainerStorage

namespace CWE

def NonSerializableObjectStoredInSession (m : ContainerStorage.Model E C S A O) (e : E) (c : C) (s : S) (a : A) (o : O) :=
  m.retained e c s a o ∧ m.writable c o = some false

def SavingUnserializableObjectsToDisk (m : ContainerStorage.Model E C S A O) (e : E) (c : C) (o : O) :=
  m.submitted e c o .disk ∧ m.writable c o = some false

namespace ContainerStorage

theorem unknown_writability {m : Model E C S A O} {e c s a o} (unknown : m.writable c o = none) :
    ¬ NonSerializableObjectStoredInSession m e c s a o ∧ ¬ SavingUnserializableObjectsToDisk m e c o := by
  constructor <;> rintro ⟨_,h⟩ <;> rw [unknown] at h <;> cases h

/-- Container storage eligibility is independent of the object's Java marker.
Members are the same default-stream observations used by the stored-members model. -/
structure Observation where
  nominal : Bool
  members : List StoredMembers.Member
  retained : Bool
  sink : Destination
  submitted : Bool

def Observation.writable (e : Observation) := StoredMembers.defaultWritable e.nominal e.members

def Observation.model (e : Observation) : Model Unit Unit Unit Unit Unit where
  writable _ _ := some e.writable
  retained _ _ _ _ _ := e.retained = true
  submitted _ _ _ sink := e.sink = sink ∧ e.submitted = true

def Observation.session (e : Observation) := NonSerializableObjectStoredInSession e.model () () () () ()
def Observation.disk (e : Observation) := SavingUnserializableObjectsToDisk e.model () () ()

def Observation.withoutMarker (e : Observation) := e.retained = true ∧ e.nominal = false

theorem Observation.session_iff (e : Observation) : e.session ↔ e.retained = true ∧ e.writable = false := by
  simp [session,NonSerializableObjectStoredInSession,model]

theorem Observation.disk_iff (e : Observation) :
    e.disk ↔ e.sink = .disk ∧ e.submitted = true ∧ e.writable = false := by
  simp [disk,SavingUnserializableObjectsToDisk,model,and_assoc]

instance (e : Observation) : Decidable e.session := decidable_of_iff _ e.session_iff.symm
instance (e : Observation) : Decidable e.disk := decidable_of_iff _ e.disk_iff.symm
instance (e : Observation) : Decidable e.withoutMarker := inferInstanceAs (Decidable (_ ∧ _))

/-- Scope and load are possible causes of a flush. A failed serialization
and an unavailable service are independent consequences. -/
structure Flush (Event Context Object : Type) where
  scope : Event → Context → Object → Scope
  memoryPressure : Event → Context → Prop
  serializationFailed : Event → Context → Object → Prop
  serviceUnavailable : Event → Context → Prop

def Flush.disrupted (f : Flush E C O) (m : Model E C S A O) (e : E) (c : C) (o : O) :=
  SavingUnserializableObjectsToDisk m e c o ∧ f.memoryPressure e c ∧
  f.serializationFailed e c o ∧ f.serviceUnavailable e c

theorem Flush.observed_disruption {f : Flush E C O} {m : Model E C S A O} {e c o}
    (bad : SavingUnserializableObjectsToDisk m e c o) (load : f.memoryPressure e c)
    (failed : f.serializationFailed e c o) (unavailable : f.serviceUnavailable e c) :
    f.disrupted m e c o := ⟨bad,load,failed,unavailable⟩

end ContainerStorage
end CWE
