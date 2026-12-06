import Vulnology.Theories.Material
import Vulnology.Theories.CheckedInput

namespace CWE.ProhibitedCode

/-- The policy classifies the resolved identity of the used code. An absent
classification says nothing about whether it was prohibited. -/
inductive Decision where
  | permitted
  | prohibited
  deriving DecidableEq, Lean.FromJson

structure Policy (Scope Target : Type) where
  scope : Scope
  rules : List (Target × Decision)

structure Use (Scope Site Target : Type) where
  scope : Scope
  site : Site
  target : Target

inductive Error (Target : Type) where
  | wrongScope
  | unclassified (target : Target)
  | ambiguous (target : Target)
  deriving DecidableEq

def Policy.decision {Scope Site Target : Type} [DecidableEq Scope] [DecidableEq Target]
    (policy : Policy Scope Target) (usage : Use Scope Site Target) : Except (Error Target) Decision := do
  if usage.scope != policy.scope then throw .wrongScope
  CheckedInput.lookupUnique (.unclassified usage.target) (.ambiguous usage.target) usage.target policy.rules

theorem Policy.decision_preserves_scope {Scope Site Target : Type} [DecidableEq Scope] [DecidableEq Target]
    (policy : Policy Scope Target) (usage : Use Scope Site Target) (decision : Decision)
    (read : policy.decision usage = .ok decision) : usage.scope = policy.scope := by
  by_cases same : usage.scope = policy.scope
  · exact same
  · simp [Policy.decision, same, bind, Except.bind] at read

/-- Positive compliance for a complete inventory requires an explicit permit
for every observed use. A missing rule cannot be substituted for a permit. -/
def AllUsesPermitted {Scope Site Target : Type} [DecidableEq Scope] [DecidableEq Target]
    (policy : Policy Scope Target) (uses : List (Use Scope Site Target)) : Prop :=
  (uses.all fun usage => (policy.decision usage).toOption == some .permitted) = true

instance {Scope Site Target : Type} [DecidableEq Scope] [DecidableEq Target]
    (policy : Policy Scope Target) (uses : List (Use Scope Site Target)) : Decidable (AllUsesPermitted policy uses) := by
  unfold AllUsesPermitted
  infer_instance

end CWE.ProhibitedCode

namespace CWE

/-- An actual use in the selected context and an explicit prohibition must
agree on the same resolved code identity. A declaration alone is not a use. -/
def UseOfProhibitedCode {Scope Site Target : Type} [DecidableEq Scope] [DecidableEq Target]
    (policy : ProhibitedCode.Policy Scope Target) (uses : List (ProhibitedCode.Use Scope Site Target)) : Prop :=
  ∃ usage ∈ uses, (policy.decision usage).toOption = some .prohibited

instance {Scope Site Target : Type} [DecidableEq Scope] [DecidableEq Target]
    (policy : ProhibitedCode.Policy Scope Target) (uses : List (ProhibitedCode.Use Scope Site Target)) :
    Decidable (UseOfProhibitedCode policy uses) := by
  unfold UseOfProhibitedCode
  infer_instance

theorem prohibited_use_at_site {S I T : Type} [DecidableEq S] [DecidableEq T]
    {policy : ProhibitedCode.Policy S T} {uses : List (ProhibitedCode.Use S I T)} {site : I} {target : T}
    (observed : ⟨policy.scope, site, target⟩ ∈ uses)
    (rule : policy.rules.filter (fun row => row.1 == target) = [(target, .prohibited)]) :
    UseOfProhibitedCode policy uses := by
  refine ⟨⟨policy.scope, site, target⟩, observed, ?_⟩
  simp [ProhibitedCode.Policy.decision, CheckedInput.lookupUnique, rule, Except.toOption]

end CWE
