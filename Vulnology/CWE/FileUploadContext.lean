import Vulnology.CWE.FileUpload
import Vulnology.CWE.ElementTypeDistinction
import Vulnology.Mod.InputListProtection
import Vulnology.CWE.InteractionWeaknesses
import Vulnology.CWE.CWE430HandlerAssignment

namespace CWE.FileUpload

/-- The type distinction and both action outcomes concern the same file.
A different assigned display is insufficient to infer a misclassification. -/
def wrongAction (m : Naming C F N A) (c : C) (f : F) (x y : N)
    (o : DistinctionObservation K A) (kinds : List K) (insecure : A → Prop) :=
  RelianceOnFileNameOrExtension m c f x y ∧ m.handling c f x = some o.effect ∧
  InsufficientTypeDistinction o kinds insecure

theorem correct_type {m : Naming C F N A} {c f x y} {o : DistinctionObservation K A} {kinds insecure}
    (proper : o.assumed = some o.actual) : ¬ wrongAction m c f x y o kinds insecure :=
  fun h => h.2.2.2.2.1 proper

/-- Either list error can precede an upload condition. Its reviewed safety
policy, the final admission of that same input and processing remain separate. -/
theorem list_chain {m : Intake R E F K} {r e f} (p : InputListProtection F I)
    (defect : PermissiveAllowlist p f ∨ IncompleteDenylist p f)
    (classified : ¬ p.validation.property f → m.dangerous e (m.kind f))
    (admitted : m.admits r e f) (consumer : m.automatic r e f) :
    UnrestrictedUploadOfFileWithDangerousType m r e f :=
  ⟨admitted,classified (defect.elim (·.2.2.2) (·.2.2.2)),consumer⟩

theorem standalone_processor {m : Intake R E F K} {r e f}
    (bad : UnrestrictedUploadOfFileWithDangerousType m r e f) (i : InterpretingInteraction R Entity Behavior I S)
    (absent : ∀ a b input perceived actual op, ¬ i.actsOnPerception r a b input perceived actual op) :
    UnrestrictedUploadOfFileWithDangerousType m r e f ∧ ¬ InterpretationConflict i r :=
  ⟨bad,no_perception_based_action_excludes_436 absent⟩

theorem permitted_handler {m : Intake R E F K} {r e f}
    (bad : UnrestrictedUploadOfFileWithDangerousType m r e f) (h : HandlerAssignment E F H)
    (permitted : ∀ file handler, h.boundary.possible e file → h.specified e file →
      h.available e file = some (some handler) → h.permits e file handler) :
    UnrestrictedUploadOfFileWithDangerousType m r e f ∧ ¬ DeploymentOfWrongHandler h e :=
  ⟨bad,permitted_assignments_exclude_wrong_handler permitted⟩

end CWE.FileUpload
