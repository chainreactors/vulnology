import Vulnology.Theories.Material
import Vulnology.CWE.CWE695LowLevelFunctionality

namespace CWE.EnterpriseCalls

inductive Component where | standalone | application | enterpriseBean
  deriving DecidableEq, Lean.FromJson

def ejb40 : CallerSpecification.Standard := ⟨.framework,"Jakarta Enterprise Beans Core","4.0 §15.2.2"⟩

end CWE.EnterpriseCalls

namespace CWE.EnterpriseBean

/-- Read the independently approved text for this deployment. Each rule
names its own catalogue quotation and its Core 4.0 interpretation. -/
def governingGuideline {Error Guideline : Type} (missing unsupported : Error)
    (quotation : CallerSpecification.Standard) (quoted modern : Guideline)
    (approved : Option CallerSpecification.Standard) : Except Error Guideline := do
  let text ← CheckedInput.require missing approved
  if text == quotation then return quoted
  if text == EnterpriseCalls.ejb40 then return modern
  throw unsupported

variable {C S T : Type}

/-- An enterprise bean's particular operation must be subject to an actual
prohibition in the standard governing this component. -/
def violates [DecidableEq C] [DecidableEq T] (enterprise bean : C → Prop)
    (governs : C → CallerSpecification.Standard → Prop) (operation : ProhibitedCode.Use C S T → Prop)
    (spec : CodeUseSpecification.Model C S T) (use : ProhibitedCode.Use C S T) : Prop :=
  enterprise use.scope ∧ bean use.scope ∧ governs use.scope spec.standard ∧ operation use ∧
    spec.required use ∧ spec.policy.decision use = .ok .prohibited

theorem to_695 [DecidableEq C] [DecidableEq T] {enterprise bean governs operation}
    {spec : CodeUseSpecification.Model C S T} {use : ProhibitedCode.Use C S T}
    (wrong : violates enterprise bean governs operation spec use) (entered : use ∈ spec.uses) :
    UseOfLowLevelFunctionality spec operation := by
  obtain ⟨_,_,_,matched,required,prohibited⟩ := wrong
  exact ⟨use,entered,required,matched,prohibited⟩

/-- A single reviewed site. Runtime entry is independent from static attribution. -/
def siteSpecification (use : ProhibitedCode.Use Unit S T) (standard : CallerSpecification.Standard)
    (decision : ProhibitedCode.Decision) (applies entered : Bool) : CodeUseSpecification.Model Unit S T :=
  ⟨⟨(),[(use.target,decision)]⟩,if entered then [use] else [],standard,fun _ => applies = true⟩

theorem site_decision [DecidableEq T] (use : ProhibitedCode.Use Unit S T) (std decision applies entered) :
    (siteSpecification use std decision applies entered).policy.decision use = .ok decision := by
  simp [siteSpecification, ProhibitedCode.Policy.decision, CheckedInput.lookupUnique, bind, Except.bind, pure, Except.pure]

def siteRestriction (use : ProhibitedCode.Use Unit S T) (standard : CallerSpecification.Standard)
    (listed applies entered : Bool) : CodeUseSpecification.Model Unit S T :=
  let spec := siteSpecification use standard .prohibited applies entered
  { spec with policy := ⟨(), if listed then [(use.target,.prohibited)] else []⟩ }

theorem restriction_decision [DecidableEq T] (use : ProhibitedCode.Use Unit S T) (std listed applies entered) :
    (siteRestriction use std listed applies entered).policy.decision use = .ok .prohibited ↔ listed = true := by
  cases listed <;> simp [siteRestriction, ProhibitedCode.Policy.decision, CheckedInput.lookupUnique,
    bind, Except.bind, pure, Except.pure]

end CWE.EnterpriseBean
