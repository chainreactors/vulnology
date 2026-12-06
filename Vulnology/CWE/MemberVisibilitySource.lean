import Vulnology.Theories.Material
import Vulnology.CWE.MemberVisibilityReport
import Vulnology.CWE.PublicNonfinalVariable
import Vulnology.CWE.Encapsulation
import Vulnology.Theories.CheckedAssessment

namespace CWE.Encapsulation.Source

/-- Byte offsets are identities only within the approved revision. -/
structure Target where
  revision : String
  owner : Nat
  site : Nat
  deriving DecidableEq, Lean.FromJson

structure Approval where
  target : Target
  reportSha256 : String
  allowed : Option Visibility
  disclosure : Option Disclosure
  critical : Option Bool
  securityVisibility : Option Visibility
  deriving Lean.FromJson

inductive Rule where | encapsulation | criticalPublic | criticalNonfinal | publicStaticNonfinal

def Rule.Evidence : Rule → Type
  | .encapsulation => MemberSurface
  | .criticalPublic => DataDeclaration
  | .criticalNonfinal => VisibleField Nat × Bool
  | .publicStaticNonfinal => VisibleField Nat

def Rule.violated : (r : Rule) → r.Evidence → Bool
  | .encapsulation => MemberSurface.violated
  | .criticalPublic => DataDeclaration.violated
  | .criticalNonfinal => fun (f, critical) =>
    decide (CriticalPublicVariableWithoutFinalModifier f.visibility f.isFinal (critical = true))
  | .publicStaticNonfinal => fun f => decide (PublicStaticFieldNotMarkedFinal f)

def Rule.Meaning : (r : Rule) → r.Evidence → Prop
  | .encapsulation, s => InsufficientEncapsulation s.boundary
  | .criticalPublic, d => CriticalDataElementDeclaredPublic d.model d.site
  | .criticalNonfinal, (f, critical) => CriticalPublicVariableWithoutFinalModifier f.visibility f.isFinal (critical = true)
  | .publicStaticNonfinal, f => PublicStaticFieldNotMarkedFinal f

theorem Rule.correct (rule : Rule) (e : rule.Evidence) :
    rule.violated e = true ↔ rule.Meaning e := by
  cases rule with
  | encapsulation => exact MemberSurface.violated_iff e
  | criticalPublic => exact DataDeclaration.violated_iff e
  | criticalNonfinal => exact decide_eq_true_iff
  | publicStaticNonfinal => exact decide_eq_true_iff

private def Declared.visibleField (d : Declared) : Except Error (VisibleField Nat) := do
  let field ← CheckedInput.require (.notData d.member.site) d.field?
  return ⟨field, d.visibility⟩

def inspect (r : Report) (target : Target) (source digest : String) (approval : Option Approval)
    (rule : Rule) : Except Error rule.Evidence := do
  let declarations ← r.read ⟨target.revision, source⟩
  let a ← CheckedInput.require .missingApproval approval
  if a.target != target then throw .wrongApprovalScope
  if a.reportSha256 != digest then throw .differentReport
  let d ← Declared.select declarations target.owner target.site
  match rule with
  | .encapsulation =>
    let allowed ← CheckedInput.require .missingAllowed a.allowed
    let disclosure ← CheckedInput.require .missingDisclosure a.disclosure
    if (disclosure == .implementation && d.member.kind != "method") ||
        (disclosure == .representation && d.member.kind != "field") then throw (.unsupportedDisclosure target.site)
    return (⟨target.site, d.visibility, allowed, disclosure⟩ : MemberSurface)
  | .criticalPublic =>
    let field ← d.visibleField
    let critical ← CheckedInput.require .missingCriticality a.critical
    let required ← CheckedInput.require .missingSecurityVisibility a.securityVisibility
    return (⟨target.site, field.visibility, critical, required⟩ : DataDeclaration)
  | .criticalNonfinal =>
    let field ← d.visibleField
    let critical ← CheckedInput.require .missingCriticality a.critical
    return (field, critical)
  | .publicStaticNonfinal => d.visibleField

def assess (r : Report) (target : Target) (source digest : String) (approval : Option Approval) (rule : Rule) :=
  (inspect r target source digest approval rule).map rule.violated

theorem positive_iff (r target source digest approval rule) :
    assess r target source digest approval rule = .ok true ↔
      ∃ e, inspect r target source digest approval rule = .ok e ∧ rule.Meaning e :=
  CheckedAssessment.positive_iff _ _ _ rule.correct

theorem negative_iff (r target source digest approval rule) :
    assess r target source digest approval rule = .ok false ↔
      ∃ e, inspect r target source digest approval rule = .ok e ∧ ¬ rule.Meaning e :=
  CheckedAssessment.negative_iff _ _ _ rule.correct

theorem error_iff (r target source digest approval rule reason) :
    assess r target source digest approval rule = .error reason ↔
      inspect r target source digest approval rule = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.Encapsulation.Source
