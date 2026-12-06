import Vulnology.CWE.InformationExposure

namespace CWE.ServerErrorDisplay

/-- The server and presentation surface are explicit. The response must come
from this server for the triggering condition at the same occurrence. -/
structure Model (Run Server Condition Artifact Information Surface : Type) where
  insertion : InformationInsertion Run Artifact Information
  respondsTo : Run → Server → Condition → Artifact → Prop
  displayedOn : Run → Artifact → Surface → Prop

def Model.presents (m : Model R S C A I V) (run : R) (server : S) (view : V) (artifact : A) : Prop :=
  m.insertion.generatedError run artifact ∧ (∃ cause, m.respondsTo run server cause artifact) ∧
    m.displayedOn run artifact view

end CWE.ServerErrorDisplay

namespace CWE

def ServerGeneratedSensitiveErrorMessage (m : ServerErrorDisplay.Model R S C A I V)
    (run : R) (server : S) (view : V) : Prop :=
  ∃ artifact information, m.presents run server view artifact ∧
    m.insertion.content.SensitiveAt run artifact information

namespace ServerErrorDisplay

theorem to_209 {m : Model R S C A I V} {r s v}
    (bad : ServerGeneratedSensitiveErrorMessage m r s v) : SensitiveErrorMessage m.insertion r := by
  obtain ⟨a,i,h,content⟩ := bad
  exact ⟨a,i,content,h.1⟩

theorem withheld {m : Model R S C A I V} {r s v} (hidden : ∀ a, ¬ m.displayedOn r a v) :
    ¬ ServerGeneratedSensitiveErrorMessage m r s v :=
  fun ⟨a,_,presented,_⟩ => hidden a presented.2.2

structure Observation where
  generated : Bool
  issuerResponded : Bool
  displayed : Bool
  containsItem : Bool
  sensitive : Bool

def Observation.model (e : Observation) : Model Unit Unit Unit Unit Unit Unit where
  insertion := {
    content := ⟨fun _ => True, fun _ _ => e.generated, fun _ _ => e.containsItem, fun _ => e.sensitive⟩
    generatedError := fun _ _ => e.generated
    writtenLog := fun _ _ => False
    insertedDebugCode := fun _ _ => False }
  respondsTo := fun _ _ _ _ => e.issuerResponded
  displayedOn := fun _ _ _ => e.displayed

theorem Observation.meaning_iff (e : Observation) :
    ServerGeneratedSensitiveErrorMessage e.model () () () ↔
      e.generated ∧ e.issuerResponded ∧ e.displayed ∧ e.containsItem ∧ e.sensitive := by
  simp [ServerGeneratedSensitiveErrorMessage, Model.presents, Observation.model,
    InformationContent.SensitiveAt, and_assoc, and_left_comm, and_comm]

instance (e : Observation) : Decidable (ServerGeneratedSensitiveErrorMessage e.model () () ()) :=
  decidable_of_iff _ e.meaning_iff.symm

theorem undisplayed_parent :
    let e : Observation := ⟨true,true,false,true,true⟩
    SensitiveErrorMessage e.model.insertion () ∧ ¬ ServerGeneratedSensitiveErrorMessage e.model () () () := by
  exact ⟨⟨(),(),⟨trivial,rfl,rfl,rfl⟩,rfl⟩, withheld (fun _ h => Bool.noConfusion h)⟩

/-- Display of a different error in the same occurrence cannot supply this artifact's presentation. -/
theorem separate_messages :
    ∃ m : Model Unit Unit Unit Bool Unit Unit,
      SensitiveErrorMessage m.insertion () ∧ (∃ a, m.presents () () () a) ∧
      ¬ ServerGeneratedSensitiveErrorMessage m () () () := by
  let m : Model Unit Unit Unit Bool Unit Unit := {
    insertion := ⟨⟨fun _ => True, fun _ _ => True, fun a _ => a = true, fun _ => True⟩,
      fun _ _ => True, fun _ _ => False, fun _ _ => False⟩
    respondsTo := fun _ _ _ _ => True
    displayedOn := fun _ a _ => a = false }
  refine ⟨m, ⟨true,(),⟨trivial,trivial,rfl,trivial⟩,trivial⟩, ⟨false,trivial,⟨(),trivial⟩,rfl⟩, ?_⟩
  rintro ⟨a,_,presented,content⟩
  exact Bool.noConfusion (presented.2.2.symm.trans content.2.2.1)

end ServerErrorDisplay
end CWE
