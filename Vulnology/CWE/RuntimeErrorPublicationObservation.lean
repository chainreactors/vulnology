import Vulnology.CWE.ErrorMessageProvenanceModel
import Vulnology.CWE.RuntimeErrorPublication

namespace CWE.RuntimeErrorPublication

/-- One reviewed occurrence, exception, artifact, information item and recipient.
Sensitivity and audience evidence are independent of generated and emitted bytes. -/
structure Observation where
  boundary : Boundary
  escaped : Bool
  emitted : Bool
  reportsException : Bool
  containsMarker : Bool
  sensitive : Bool
  available : Bool
  authorized : Option Bool
  externalOrigin : Bool
  outsideAppControl : Bool

def Observation.model (e : Observation) : Model Unit Unit Unit Unit Unit Unit where
  provenance := {
    insertion := {
      content := ⟨fun _ => True, fun _ _ => e.emitted, fun _ _ => e.containsMarker, fun _ => e.sensitive⟩
      generatedError := fun _ _ => e.emitted
      writtenLog := fun _ _ => False
      insertedDebugCode := fun _ _ => False }
    identifiesError := fun _ _ _ => e.escaped
    createsOwnMessage := fun _ _ _ _ => e.emitted ∧ !e.externalOrigin
    performs := fun _ _ => True
    externallyGenerates := fun _ _ _ => e.externalOrigin
    notDirectlyGeneratedOrControlled := fun _ _ _ => e.outsideAppControl }
  escapes := fun b _ _ _ => b = e.boundary ∧ e.escaped
  reports := fun _ _ _ _ => e.reportsException
  obtainable := fun _ _ _ _ => e.available
  authorization := fun _ _ => e.authorized

theorem Observation.finding_iff (e : Observation) (b : Boundary) :
    finding b e.model () () ↔ (e.emitted ∧ e.containsMarker ∧ e.sensitive) ∧
      (b = e.boundary ∧ e.escaped) ∧ e.reportsException ∧ e.available := by
  simp [finding, Observation.model, InformationContent.SensitiveAt, and_assoc, and_left_comm, and_comm]

instance (b : Boundary) (e : Observation) : Decidable (finding b e.model () ()) :=
  decidable_of_iff _ (e.finding_iff b).symm

def ownPage (b : Boundary) : Observation :=
  ⟨b,true,true,true,true,true,true,some false,false,false⟩

theorem application_can_report (b : Boundary) :
    finding b (ownPage b).model () () ∧ ¬ ExternallyGeneratedSensitiveError (ownPage b).model.provenance () := by
  constructor
  · exact ((ownPage b).finding_iff b).2 (by simp [ownPage])
  · rintro ⟨_,_,_,_,_,_,h,_⟩
    cases h

theorem operator_can_receive (b : Boundary) :
    let e := { ownPage b with authorized := some true }
    finding b e.model () () ∧ ¬ ExposureOfSensitiveInformation e.model.exposure () := by
  dsimp only
  constructor
  · apply (Observation.finding_iff _ b).2
    simp [ownPage]
  · rintro ⟨_,_,_,_,_,denied⟩
    cases denied

end CWE.RuntimeErrorPublication
