import Vulnology.CWE.AuthorizationRules
import Vulnology.CWE.EarlyValidationRelations

namespace CWE

/-- The URL may still be partially parsed when authorization examines it. The
canonicalization represents the remaining resolution of this same input. A
complete interpretation observed at the check is independent of its spelling. -/
inductive URLInterpretation where | unresolved | resolved
  deriving DecidableEq

structure URLAuthorizationOrder (Request URL Moment : Type) where
  canonical : Canonicalization Request URL
  sequence : ValidationOrder canonical.transformation Moment
  authorization : Authorization Request
  webTarget : Request → Prop
  interpretation : Request → URLInterpretation
  scopeBinding : ∀ r, sequence.validation.validation.Applies r ↔ authorization.Applies r
  checkBinding : ∀ r, sequence.validation.site.check r = authorization.check r

/-- The effective decision uses an unresolved request URL at a boundary whose
policy requires full resolution first. An eventual resource access is separate. -/
def AuthorizationBeforeParsingAndCanonicalization (m : URLAuthorizationOrder R U T) (r : R) : Prop :=
  m.webTarget r ∧ m.authorization.Applies r ∧ m.interpretation r = .unresolved ∧
    m.sequence.requiresTransformFirst r ∧ m.sequence.reliesOnPrecheck r ∧ (∃ d, m.authorization.check r = some d) ∧
    ¬ (m.canonical.transformation.Applied r ∧ m.sequence.order.before (m.sequence.transformedAt r) (m.sequence.checkedAt r))

namespace URLAuthorizationOrder

theorem to_order {R U T : Type} {m : URLAuthorizationOrder R U T} {r : R}
    (early : AuthorizationBeforeParsingAndCanonicalization m r) (completed : m.canonical.transformation.Applied r)
    (afterCheck : m.sequence.CheckBeforeTransform r) : IncorrectBehaviorOrder m.sequence.behaviors := by
  obtain ⟨_,scope,_,required,relies,decision,_⟩ := early
  apply m.sequence.decisive_implies_incorrectBehaviorOrder
  exact ⟨(m.scopeBinding r).mpr scope,completed,required,relies,m.checkBinding r ▸ decision,afterCheck⟩

theorem to_incorrect {R U T : Type} {m : URLAuthorizationOrder R U T} {r : R} {d : Bool} {entitled : R → U → Prop}
    (early : AuthorizationBeforeParsingAndCanonicalization m r) (decision : m.authorization.check r = some d)
    (policy : m.authorization.access.intended r ↔ entitled r (m.canonical.transformation.output r))
    (mismatch : ¬ (d = true ↔ entitled r (m.canonical.transformation.output r))) : IncorrectAuthorization m.authorization r :=
  ⟨early.2.1,d,decision,fun agrees => mismatch (agrees.trans policy)⟩

theorem resolved_equivalence {R U T : Type} {m : URLAuthorizationOrder R U T} {r : R}
    (completed : m.canonical.transformation.Applied r) :
    m.canonical.equivalent (m.canonical.transformation.input r) (m.canonical.transformation.output r) ∧
      m.canonical.canonical (m.canonical.transformation.output r) :=
  ⟨m.canonical.equivalentOutput r _ _ completed,m.canonical.canonicalOutput r _ _ completed⟩

/-- Equivalent spellings preserve a correct verdict when the reviewed policy
is representation-invariant and the check implements it at its actual input. -/
theorem invariant_decision {R U T : Type} {m : URLAuthorizationOrder R U T} {r : R} {d : Bool} {permit : R → U → Prop}
    (completed : m.canonical.transformation.Applied r) (checked : m.authorization.check r = some d)
    (reference : m.authorization.access.intended r ↔ permit r (m.canonical.transformation.output r))
    (atInput : d = true ↔ permit r (m.canonical.transformation.input r))
    (invariant : ∀ x y, m.canonical.equivalent x y → (permit r x ↔ permit r y)) : ¬ IncorrectAuthorization m.authorization r := by
  rintro ⟨_,other,observed,wrong⟩
  obtain rfl : other = d := Option.some.inj (observed.symm.trans checked)
  exact wrong ((atInput.trans (invariant _ _ (resolved_equivalence completed).1)).trans reference.symm)

end URLAuthorizationOrder
end CWE
