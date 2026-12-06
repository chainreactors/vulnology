import Vulnology.Mod.CallerSpecification
import Vulnology.CWE.CWE1177UseOfProhibitedCode

namespace CWE.CodeUseSpecification

/-- A prohibition, its governing standard and its applicability to an actual
use are independent evidence. Classification retains the existing exact,
unique code-identity lookup; no missing policy becomes a prohibition. -/
structure Model (Scope Site Target : Type) where
  policy : ProhibitedCode.Policy Scope Target
  uses : List (ProhibitedCode.Use Scope Site Target)
  standard : CallerSpecification.Standard
  required : ProhibitedCode.Use Scope Site Target → Prop

variable {Scope Site Target : Type} [DecidableEq Scope] [DecidableEq Target]

def Model.caller (m : Model Scope Site Target) :
    CallerSpecification.Model Scope Target (ProhibitedCode.Use Scope Site Target) Unit CallerSpecification.Standard where
  behavior standard := {
    inScope scope := scope = m.policy.scope
    specified scope target usage := standard = m.standard ∧ usage.scope = scope ∧ usage.target = target ∧
      ∃ decision, m.policy.decision usage = .ok decision
    performs _ _ usage _ := usage ∈ m.uses
    conforms _ _ usage _ := m.policy.decision usage = .ok .permitted }
  required _ _ usage origin standard := origin = m.standard.origin ∧ standard = m.standard ∧ m.required usage

def Model.Violation (m : Model Scope Site Target) : Prop :=
  ∃ usage ∈ m.uses, m.required usage ∧ m.policy.decision usage = .ok .prohibited

/-- This correspondence constructs the parent from the same observed uses
and explicit policy. It does not assume a logical implication from taxonomy. -/
theorem violation_iff_caller (m : Model Scope Site Target) :
    m.Violation ↔ ImproperFollowingOfSpecificationByCaller m.caller m.policy.scope := by
  constructor
  · rintro ⟨usage, member, required, prohibited⟩
    refine ⟨m.standard.origin, m.standard, rfl, usage.target, usage, (),
      ⟨⟨rfl, m.policy.decision_preserves_scope usage _ prohibited, rfl, .prohibited, prohibited⟩,
        ⟨rfl, rfl, required⟩⟩, member, ?_⟩
    change m.policy.decision usage ≠ .ok .permitted
    rw [prohibited]
    intro impossible
    cases impossible
  · rintro ⟨origin, standard, _, target, usage, _, ⟨⟨_, _, _, decision, classified⟩, _, _, required⟩,
      member, contrary⟩
    refine ⟨usage, member, required, ?_⟩
    cases decision with
    | prohibited => exact classified
    | permitted => exact False.elim (contrary classified)

theorem violation_has_prohibited_use {m : Model Scope Site Target} (wrong : m.Violation) :
    UseOfProhibitedCode m.policy m.uses := by
  rcases wrong with ⟨usage, member, _, prohibited⟩
  exact ⟨usage, member, by rw [prohibited]; rfl⟩

end CWE.CodeUseSpecification
