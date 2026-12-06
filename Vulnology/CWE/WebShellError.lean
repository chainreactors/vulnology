import Vulnology.CWE.ErrorMessageProvenanceModel

namespace CWE.WebShellError

structure Model (Occurrence Artifact Information Operation Condition Recipient : Type) where
  provenance : ErrorMessageProvenance Occurrence Artifact Information Operation Condition
  webOperation : Occurrence → Operation → Prop
  unhandled : Occurrence → Operation → Condition → Prop
  shellReports : Occurrence → Operation → Condition → Artifact → Prop
  indicates : Artifact → Information → Condition → Prop
  obtainable : Occurrence → Artifact → Recipient → Information → Prop

variable {O A I Op C P : Type}

def Model.reported (m : Model O A I Op C P) (o : O) (op : Op) (c : C) (a : A) (i : I) (p : P) : Prop :=
  m.provenance.insertion.content.inScope o ∧ m.provenance.insertion.content.produced o a ∧
  m.provenance.insertion.content.contains a i ∧ m.provenance.insertion.generatedError o a ∧
  m.provenance.performs o op ∧ m.webOperation o op ∧ m.unhandled o op c ∧
  m.shellReports o op c a ∧ m.indicates a i c ∧ m.obtainable o a p i

def _root_.CWE.WebApplicationExceptionDisclosedByShellError (m : Model O A I Op C P) (o : O) (p : P) : Prop :=
  ∃ a i op c, m.reported o op c a i p

theorem handled {m : Model O A I Op C P} {o p} (safe : ∀ op c, ¬ m.unhandled o op c) :
    ¬ WebApplicationExceptionDisclosedByShellError m o p := by
  rintro ⟨a,i,op,c,_,_,_,_,_,_,escaped,_⟩
  exact safe op c escaped

theorem withheld {m : Model O A I Op C P} {o p} (privateBody : ∀ a i, ¬ m.obtainable o a p i) :
    ¬ WebApplicationExceptionDisclosedByShellError m o p := by
  rintro ⟨a,i,_,_,_,_,_,_,_,_,_,_,_,available⟩
  exact privateBody a i available

theorem to_external_error {m : Model O A I Op C P} {o p}
    (bad : WebApplicationExceptionDisclosedByShellError m o p)
    (sensitive : ∀ a i op c, m.reported o op c a i p → m.provenance.insertion.content.sensitive i)
    (external : ∀ op c a, m.shellReports o op c a → m.provenance.externallyGenerates o op a ∧
      m.provenance.notDirectlyGeneratedOrControlled o op a) : ExternallyGeneratedSensitiveError m.provenance o := by
  obtain ⟨a,i,op,c,h⟩ := bad
  have privateItem := sensitive a i op c h
  obtain ⟨scope,produced,contains,generated,performed,_,_,reports,_,_⟩ := h
  exact ⟨a,i,op,⟨scope,produced,contains,privateItem⟩,generated,performed,external op c a reports⟩

structure Observation where
  web : Bool
  escaped : Bool
  shell : Bool
  emitted : Bool
  identifies : Bool
  available : Bool
  sensitive : Option Bool
  independent : Option Bool

def Observation.model (v : Observation) : Model Unit Unit Unit Unit Unit Unit where
  provenance := {
    insertion := {
      content := ⟨fun _ => True,fun _ _ => v.emitted,fun _ _ => v.identifies,fun _ => v.sensitive = some true⟩
      generatedError := fun _ _ => v.emitted
      writtenLog := fun _ _ => False
      insertedDebugCode := fun _ _ => False }
    identifiesError := fun _ _ _ => v.escaped
    createsOwnMessage := fun _ _ _ _ => False
    performs := fun _ _ => True
    externallyGenerates := fun _ _ _ => v.shell
    notDirectlyGeneratedOrControlled := fun _ _ _ => v.independent = some true }
  webOperation := fun _ _ => v.web
  unhandled := fun _ _ _ => v.escaped
  shellReports := fun _ _ _ _ => v.shell
  indicates := fun _ _ _ => v.identifies
  obtainable := fun _ _ _ _ => v.available

theorem Observation.checked (v : Observation) : WebApplicationExceptionDisclosedByShellError v.model () () ↔
    v.web = true ∧ v.escaped = true ∧ v.shell = true ∧ v.emitted = true ∧ v.identifies = true ∧ v.available = true := by
  simp [WebApplicationExceptionDisclosedByShellError,Model.reported,Observation.model,and_assoc,and_left_comm,and_comm]

theorem public_diagnostic :
    let v : Observation := ⟨true,true,true,true,true,true,some false,some true⟩
    WebApplicationExceptionDisclosedByShellError v.model () () ∧ ¬ ExternallyGeneratedSensitiveError v.model.provenance () := by
  dsimp only
  refine ⟨(Observation.checked _).2 (by decide),?_⟩
  rintro ⟨_,_,_,⟨_,_,_,h⟩,_⟩
  cases h

end CWE.WebShellError
