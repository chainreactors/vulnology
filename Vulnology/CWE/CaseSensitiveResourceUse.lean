import Vulnology.CWE.Comparison

/-! Case handling compares the actual resource reference with its bound
canonical name, under independently approved target case semantics. The
consumer is a fixed continuation of the actual comparison result. Replacing
only that result by the approved target result must repair the outcome; an
unrelated bug plus case-varying strings cannot supply this evidence. -/
namespace CWE

structure CaseSensitiveResourceUse (Occurrence : Type u) (Name : Type v)
    (Resource : Type w) (Behavior : Type x) where
  comparison : Comparison Occurrence Name Bool
  resource : Occurrence → Resource
  canonicalName : Resource → Name
  caseVariant : Name → Name → Prop
  targetEquivalent : Resource → Name → Name → Bool
  consume : Occurrence → Bool → Behavior
  actualUse : Occurrence → Resource → Behavior → Prop
  correct : Occurrence → Behavior → Prop

end CWE
