import Vulnology.Theories.Material
import Vulnology.CWE.AdministratorControl
import Vulnology.CWE.UiPreviewSource
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest

namespace CWE.AdministratorControl.Preview

structure Requirement where
  environment : String
  field : String
  visible : Bool
  deriving Lean.FromJson

/-- The host reviews a deployment in which this closed preview is the entire
setting interface, and the named administrators may operate every listed input. -/
structure Deployment where
  reportRevision : String
  environment : String
  control : String
  field : String
  actor : String
  desiredVisibility : Bool
  administrators : Option (List String)
  completeCheckboxInterface : Option (List String)
  requirements : Option (List Requirement)
  deriving Lean.FromJson

structure Review where
  release : UI.Preview.Approval
  deployment : Deployment

inductive Error where
  | preview (reason : UI.Preview.Error)
  | differentReport | invalidSelection | differentField | incompleteInterface | invalidRequirement
  | missingAdministrators | missingRequirements
  deriving DecidableEq

structure Evidence where
  security : Bool
  administrator : Bool
  needed : Bool
  desired : Bool
  visibility : List Bool

/-- Each index identifies one independently selectable, exhaustively observed
checkbox configuration. Repeated visible results preserve distinct routes. -/
abbrev Evidence.model (e : Evidence) : SecurityAdministration Unit Unit (Fin e.visibility.length) Bool where
  usesSecurityFeature _ := e.security = true
  administrator _ _ := e.administrator = true
  needed _ v := e.needed = true ∧ v = e.desired
  available _ _ _ := True
  delivers _ route v := e.visibility.get route = v

def Evidence.finding (e : Evidence) :=
  LackOfAdministratorControlOverSecurity e.model () () e.desired

instance (e : Evidence) : Decidable e.finding := by
  apply decidable_of_iff (e.security = true ∧ e.administrator = true ∧ e.needed = true ∧ e.desired ∉ e.visibility)
  simp [Evidence.finding, LackOfAdministratorControlOverSecurity, SecurityAdministration.CanSet,
    Evidence.model, List.mem_iff_get]

def inspect (r : UI.Preview.Report) (source sr rr : String) (review : Review) : Except Error Evidence := do
  let d := review.deployment
  if !SourceDigest.isSha256 sr || !SourceDigest.isSha256 rr || d.reportRevision != rr then throw .differentReport
  if d.environment.isEmpty || d.actor.isEmpty then throw .invalidSelection
  let interaction ← (UI.Preview.inspect r source sr rr d.control (some review.release)).mapError Error.preview
  if interaction.occurrence.target != d.field then throw .differentField
  let inputs ← CheckedInput.require .incompleteInterface d.completeCheckboxInterface
  if inputs != r.inputs then throw .incompleteInterface
  let admins ← CheckedInput.require .missingAdministrators d.administrators
  if !admins.Nodup || admins.any String.isEmpty then throw .invalidSelection
  let needs ← CheckedInput.require .missingRequirements d.requirements
  if needs.any (fun n => n.environment.isEmpty || !review.release.fields.contains n.field) then throw .invalidRequirement
  let required := needs.any fun n => n.environment == d.environment && n.field == d.field && n.visible == d.desiredVisibility
  return ⟨interaction.security, admins.contains d.actor, required, d.desiredVisibility,
    r.states.map (fun state => state.contains d.field)⟩

def rule : SourceInspection.Rule UI.Preview.Report Review Error Evidence where
  inspect := inspect
  meaning := Evidence.finding
  decideMeaning _ := inferInstance

end CWE.AdministratorControl.Preview
