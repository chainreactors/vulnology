import Vulnology.Mod.PasswordAgingModel

/-! Optional deployment/compliance relevance. This explicit policy view can
exclude a modern no-rotation recommendation while the literal historical CWE
classification remains true. Unknown relevance is handled by the protocol. -/
namespace CWE

structure PasswordAgingPolicyView (Context : Type u) (Subject : Type v)
    (Credential : Type w) where
  agingRelevant : Context → Subject → Credential → Prop

variable {Context : Type u} {Subject : Type v}
  {Credential : Type w} {Period : Type x}

def PasswordAgingPolicyView.RelevantMissing
    (view : PasswordAgingPolicyView Context Subject Credential)
    (m : PasswordAging Context Subject Credential Period) (context : Context) : Prop :=
  view.agingRelevant context (m.subject context) (m.credential context) ∧
    NotUsingPasswordAging m context

def PasswordAgingPolicyView.RelevantLong
    (view : PasswordAgingPolicyView Context Subject Credential)
    (m : PasswordAging Context Subject Credential Period) (context : Context) : Prop :=
  view.agingRelevant context (m.subject context) (m.credential context) ∧
    LongPasswordAgingExpiration m context

theorem PasswordAgingPolicyView.relevantMissing_implies_literal
    (view : PasswordAgingPolicyView Context Subject Credential)
    (m : PasswordAging Context Subject Credential Period) (context : Context)
    (relevant : view.RelevantMissing m context) : NotUsingPasswordAging m context :=
  relevant.2

theorem PasswordAgingPolicyView.relevantLong_implies_literal
    (view : PasswordAgingPolicyView Context Subject Credential)
    (m : PasswordAging Context Subject Credential Period) (context : Context)
    (relevant : view.RelevantLong m context) : LongPasswordAgingExpiration m context :=
  relevant.2

end CWE
