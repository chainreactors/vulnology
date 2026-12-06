import Vulnology.Theories.EventOrder

namespace CWE

/-- The literal description: actual use of a temporary/supporting resource,
followed by a known cleanup boundary and positively observed incomplete cleanup.
Sensitivity and the multi-step refinement are deliberately independent. -/
structure SupportingResourceCleanup (Resource Moment : Type) extends EventOrder.Strict Moment where
  inScope : Resource → Moment → Prop
  temporaryOrSupporting : Resource → Prop
  used : Resource → Moment → Prop
  cleanupDue : Resource → Moment → Prop
  remains : Resource → Moment → Prop
  completedAsRequired : Resource → Moment → Option Bool

def IncompleteCleanup (m : SupportingResourceCleanup Resource Moment)
    (resource : Resource) (boundary : Moment) : Prop :=
  m.inScope resource boundary ∧ m.temporaryOrSupporting resource ∧
    (∃ used, m.before used boundary ∧ m.used resource used) ∧
    m.cleanupDue resource boundary ∧ m.remains resource boundary ∧
    m.completedAsRequired resource boundary = some false

theorem completed_cleanup_excludes_459 {m : SupportingResourceCleanup Resource Moment}
    {resource boundary} (complete : m.completedAsRequired resource boundary = some true) :
    ¬ IncompleteCleanup m resource boundary := by
  rintro ⟨_,_,_,_,_,incomplete⟩
  rw [complete] at incomplete
  contradiction

/-- The fixed 5.0 Relationship note narrows to actual multi-step shutdown,
crucial omitted/impossible work and remaining removal-obligated potentially
sensitive data. This view has no automatic taxonomy or literal entailment. -/
structure MultistepSupportingCleanup (Process Step Resource Moment Information : Type) where
  inScope : Process → Prop
  actualEnd : Process → Resource → Moment → Prop
  stage : Process → Step → Prop
  genuineStages : Process → Step → Step → Prop
  crucial : Process → Step → Prop
  omitted : Process → Step → Prop
  impossible : Process → Step → Prop
  potentiallySensitive : Information → Prop
  mustRemove : Process → Resource → Moment → Information → Prop
  remains : Process → Resource → Moment → Information → Prop

def IncompleteMultistepCleanup
    (m : MultistepSupportingCleanup Process Step Resource Moment Information)
    (process : Process) : Prop :=
  m.inScope process ∧ ∃ first second crucial resource boundary information,
    first ≠ second ∧ m.genuineStages process first second ∧
    m.stage process first ∧ m.stage process second ∧ m.stage process crucial ∧
    m.crucial process crucial ∧ (m.omitted process crucial ∨ m.impossible process crucial) ∧
    m.actualEnd process resource boundary ∧ m.potentiallySensitive information ∧
    m.mustRemove process resource boundary information ∧ m.remains process resource boundary information

end CWE
