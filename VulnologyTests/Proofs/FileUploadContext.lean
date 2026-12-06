import Vulnology.CWE.FileUploadContext

namespace VulnologyTests.Proofs.FileUploadContext

theorem case_434_list_chain : (
open CWE CWE.FileUpload in ∀ {R E F K I : Type} {m : Intake R E F K} {r e f} (p : InputListProtection F I), (PermissiveAllowlist p f ∨ IncompleteDenylist p f) → (¬ p.validation.property f → m.dangerous e (m.kind f)) → m.admits r e f → m.automatic r e f → UnrestrictedUploadOfFileWithDangerousType m r e f
) :=
@CWE.FileUpload.list_chain

theorem case_434_single_component : (
open CWE CWE.FileUpload in ∀ {R E F K C B I S : Type} {m : Intake R E F K} {r e f}, UnrestrictedUploadOfFileWithDangerousType m r e f → ∀ i : InterpretingInteraction R C B I S, (∀ a b input perceived actual op, ¬ i.actsOnPerception r a b input perceived actual op) → UnrestrictedUploadOfFileWithDangerousType m r e f ∧ ¬ InterpretationConflict i r
) :=
@CWE.FileUpload.standalone_processor

theorem case_434_permitted_handler : (
open CWE CWE.FileUpload in ∀ {R E F K H : Type} {m : Intake R E F K} {r e f}, UnrestrictedUploadOfFileWithDangerousType m r e f → ∀ h : HandlerAssignment E F H, (∀ file handler, h.boundary.possible e file → h.specified e file → h.available e file = some (some handler) → h.permits e file handler) → UnrestrictedUploadOfFileWithDangerousType m r e f ∧ ¬ DeploymentOfWrongHandler h e
) :=
@CWE.FileUpload.permitted_handler

end VulnologyTests.Proofs.FileUploadContext
