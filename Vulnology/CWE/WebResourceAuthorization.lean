import Vulnology.Theories.Material
import Vulnology.CWE.AuthorizationRules

namespace CWE.WebResourceAuthorization

inductive Target where | url | script | file
  deriving DecidableEq, Lean.FromJson

/-- A request fixes the web application, caller, operation, resource and state.
Restrictions and intended entitlements are independently supplied policy. -/
structure Model (Request : Type u) where
  target : Request → Option Target
  restricted : Request → Prop
  authorization : Authorization Request

/-- Every allow must be entitled and every actual capability must respect the
decision. A performed, enforced denial suffices even for an entitled caller. -/
def Model.adequate (m : Model R) (r : R) : Prop :=
  ∃ d, m.authorization.check r = some d ∧ (d = true → m.authorization.access.intended r) ∧
    (m.authorization.access.effective r → d = true)

end CWE.WebResourceAuthorization

namespace CWE

def DirectRequest (m : WebResourceAuthorization.Model R) (r : R) : Prop :=
  (m.target r).isSome = true ∧ m.restricted r ∧ m.authorization.Applies r ∧ ¬ m.adequate r

namespace WebResourceAuthorization

theorem all_restricted_iff (m : Model R) :
    (∀ r, ¬ DirectRequest m r) ↔ ∀ r, (m.target r).isSome = true → m.restricted r →
      m.authorization.Applies r → m.adequate r := by
  classical
  simp [DirectRequest]

/-- A prerequisite matters only when successful completion is required by
the authorization policy for this request. -/
theorem skipped_prerequisite {m : Model R} {r} {completed : Prop}
    (target : (m.target r).isSome = true) (restricted : m.restricted r) (applies : m.authorization.Applies r)
    (required : m.authorization.access.intended r → completed) (skipped : ¬ completed)
    (effective : m.authorization.access.effective r) : DirectRequest m r := by
  refine ⟨target, restricted, applies, ?_⟩
  rintro ⟨_, _, entitled, enforced⟩
  exact skipped (required (entitled (enforced effective)))

/-- One host-reviewed request, shared by finite evidence and counterexamples. -/
structure Assessment where
  target : Option Target
  restricted : Bool
  inScope : Bool
  required : Bool
  entitled : Bool
  decision : Option Bool
  effective : Bool

def Assessment.model (e : Assessment) : Model Unit where
  target _ := e.target
  restricted _ := e.restricted = true
  authorization := {
    access := ⟨fun _ => e.inScope = true, fun _ => e.entitled = true, fun _ => e.restricted = true,
      fun _ => e.effective = true⟩
    required := fun _ => e.required = true
    check := fun _ => e.decision }

instance (e : Assessment) : Decidable (DirectRequest e.model ()) := by
  unfold DirectRequest Model.adequate Authorization.Applies Assessment.model
  infer_instance

end WebResourceAuthorization
end CWE
