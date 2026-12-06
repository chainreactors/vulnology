import Vulnology.Theories.Material
import Vulnology.CWE.AppliedSetting
import Vulnology.CWE.DataInitializerReport
import Vulnology.Theories.CheckedAssessment
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest

namespace CWE.AppliedSettingSource

structure Origin where
  site : Nat
  environment : Option String
  deriving DecidableEq, Lean.FromJson

abbrev Assignment := AppliedSetting Nat Origin String
abbrev Settings := List (String × String)

structure Selection where
  scope : SourcePolicy.Scope
  reportRevision : String
  settingsRevision : String
  site : Nat
  environment : String
  parameter : Option Nat
  deriving Lean.FromJson

inductive Error where
  | report (reason : DataInitializerSource.Error)
  | differentSource | differentReport | differentSettings | differentSite | invalidEnvironment
  | missingEnvironment | duplicateEnvironment | wrongParameter | unsupportedValue
  | differentPolicyEnvironment | missingFact (name : String)
  deriving DecidableEq

/-- The compiler resolves the returned local and the actual initializer. A
configuration argument carries its formal's declaration and its installation;
a literal or file constant carries its own source location. -/
def read (r : DataInitializerSource.Report) (source sr rr : String) (settings : Settings) (sd : String)
    (s : Selection) : Except Error Assignment := do
  if !SourceDigest.isSha256 sr || s.scope.revision != sr || r.source_sha256 != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || s.reportRevision != rr then throw .differentReport
  if !SourceDigest.isSha256 sd || s.settingsRevision != sd then throw .differentSettings
  if s.site != r.«local».site then throw .differentSite
  if s.environment.isEmpty then throw .invalidEnvironment
  let configured ← CheckedInput.lookupUnique .missingEnvironment .duplicateEnvironment s.environment settings
  let i ← (r.read s.scope source s.site).mapError Error.report
  match i.value with
  | .argument formal =>
    if s.parameter != some formal then throw .wrongParameter
    if !(r.caller.parameters.any fun p => p.site == formal && p.type == "string") then throw .unsupportedValue
    return ⟨.initialize, s.site, ⟨formal, some s.environment⟩, configured⟩
  | .text value =>
    if s.parameter.isSome then throw .wrongParameter
    let site := match i.form with | .literal => r.«local».value.start_byte | .symbolic id => id
    return ⟨.initialize, s.site, ⟨site, none⟩, value⟩
  | _ => throw .unsupportedValue

structure Rule (Review Evidence : Type) where
  selection : Review → Selection
  policyEnvironment : Review → String
  interpret : Assignment → Review → Except Error Evidence
  check : Evidence → Bool
  meaning : Evidence → Prop
  correct : ∀ e, check e = true ↔ meaning e

def inspect (rule : Rule R E) (r : DataInitializerSource.Report) (source sr rr : String) (settings : Settings) (sd : String) (review : R) : Except Error E := do
  let selected := rule.selection review
  if rule.policyEnvironment review != selected.environment then throw .differentPolicyEnvironment
  let event ← read r source sr rr settings sd selected
  rule.interpret event review

def assess (rule : Rule R E) (r source sr rr settings sd review) :=
  (inspect rule r source sr rr settings sd review).map rule.check

theorem positive_iff (rule : Rule R E) (r source sr rr settings sd review) :
    assess rule r source sr rr settings sd review = .ok true ↔
      ∃ e, inspect rule r source sr rr settings sd review = .ok e ∧ rule.meaning e :=
  CheckedAssessment.positive_iff _ _ _ rule.correct

theorem negative_iff (rule : Rule R E) (r source sr rr settings sd review) :
    assess rule r source sr rr settings sd review = .ok false ↔
      ∃ e, inspect rule r source sr rr settings sd review = .ok e ∧ ¬ rule.meaning e :=
  CheckedAssessment.negative_iff _ _ _ rule.correct

theorem error_iff (rule : Rule R E) (r source sr rr settings sd review reason) :
    assess rule r source sr rr settings sd review = .error reason ↔
      inspect rule r source sr rr settings sd review = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.AppliedSettingSource
