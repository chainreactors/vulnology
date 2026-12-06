import Vulnology.Theories.Material
import Vulnology.CWE.ExternallyControlledSetting
import Vulnology.CWE.AppliedSettingSource

namespace CWE.SettingControl.Source
open AppliedSettingSource

structure Grant where
  actor : String
  field : String
  value : String
  deriving Lean.FromJson

structure Review where
  selection : Selection
  otherRevision : String
  actor : String
  policyEnvironment : String
  configurationSites : Option (List Nat)
  users : Option (List String)
  boundaryMembers : Option (List String)
  grants : Option (List Grant)
  deriving Lean.FromJson

structure Evidence where
  actor : String
  first : Assignment
  second : Assignment
  configuration : Bool
  user : Bool
  inside : Bool
  firstAllowed : Bool
  secondAllowed : Bool

/-- The singleton types name the reviewed actor and target. Bool indexes the
two admitted source snapshots at the same setting in the same installation. -/
abbrev Evidence.model (e : Evidence) : SettingControl Unit Unit Bool String :=
  ⟨fun _ => e.configuration = true, fun _ => e.user = true, fun _ _ => e.inside = true,
   fun _ _ b => (if b then e.secondAllowed else e.firstAllowed) = true,
   fun _ b => some (if b then e.second.value else e.first.value)⟩

abbrev Evidence.meaning (e : Evidence) := ExternalControlOfSystemOrConfigurationSetting e.model ()

def Evidence.check (e : Evidence) : Bool :=
  e.configuration && e.user && !e.inside && e.firstAllowed && e.secondAllowed && decide (e.first.value ≠ e.second.value)

private theorem correct (e : Evidence) : e.check = true ↔ e.meaning := by
  simp only [Evidence.check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨config, user⟩, out⟩, first⟩, second⟩, diff⟩
    exact ⟨(), false, true, config, user, by simp [Evidence.model, out], first, second, _, _, rfl, rfl, diff⟩
  · rintro ⟨_, a, b, config, user, out, left, right, x, y, hx, hy, diff⟩
    cases a <;> cases b <;> simp_all [Evidence.model]
    exact Ne.symm diff

inductive Error where
  | source (detail : AppliedSettingSource.Error)
  | invalidActor | wrongPolicyEnvironment | differentContext | noInputContrast | missingPolicy (field : String)
  deriving DecidableEq

def inspect (r : DataInitializerSource.Report) (source sr rr : String)
    (left right : Settings) (ld rd : String) (a : Review) : Except Error Evidence := do
  let s := a.selection
  if a.actor.isEmpty then throw .invalidActor
  if a.policyEnvironment != s.environment then throw .wrongPolicyEnvironment
  let first ← (AppliedSettingSource.read r source sr rr left ld s).mapError Error.source
  let second ← (AppliedSettingSource.read r source sr rr right rd {s with settingsRevision := a.otherRevision}).mapError Error.source
  let other (rows : Settings) := rows.filter (fun p => p.1 != s.environment)
  let before := other left
  let after := other right
  if !(before.map Prod.fst).Nodup || !(after.map Prod.fst).Nodup ||
      !(before.all after.contains && after.all before.contains) then throw .differentContext
  let value (rows : Settings) := CheckedInput.lookupUnique (.source .missingEnvironment) (.source .duplicateEnvironment) s.environment rows
  let v₁ ← value left
  let v₂ ← value right
  if v₁ == v₂ then throw .noInputContrast
  let sites ← CheckedInput.require (.missingPolicy "configurationSites") a.configurationSites
  let users ← CheckedInput.require (.missingPolicy "users") a.users
  let members ← CheckedInput.require (.missingPolicy "boundaryMembers") a.boundaryMembers
  let grants ← CheckedInput.require (.missingPolicy "grants") a.grants
  let canSupply v := grants.any fun g => g.actor == a.actor && g.field == s.environment && g.value == v
  return ⟨a.actor, first, second, sites.contains s.site, users.contains a.actor, members.contains a.actor,
    canSupply v₁, canSupply v₂⟩

def assess (r source sr rr left right ld rd a) := (inspect r source sr rr left right ld rd a).map Evidence.check

theorem positive_iff (r source sr rr left right ld rd a) : assess r source sr rr left right ld rd a = .ok true ↔
    ∃ e, inspect r source sr rr left right ld rd a = .ok e ∧ e.meaning := CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source sr rr left right ld rd a) : assess r source sr rr left right ld rd a = .ok false ↔
    ∃ e, inspect r source sr rr left right ld rd a = .ok e ∧ ¬ e.meaning := CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r source sr rr left right ld rd a reason) :
    assess r source sr rr left right ld rd a = .error reason ↔ inspect r source sr rr left right ld rd a = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.SettingControl.Source
