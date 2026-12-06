import Vulnology.CWE.UrlAuthorizationOrder
import Vulnology.Mod.ValidationOrder

namespace CWE.URLNamespace
open URLAuthorizationOrder

/-- The lookup records the URL operand that selected a policy namespace for
this request, the resulting decision, and the contract for those keys.
An upstream canonical-only admission contract can protect a raw lookup. -/
structure Lookup (Request URL : Type) where
  usedKey : Request → Option URL
  decisionAt : Request → URL → Option Bool
  expectsCanonical : Request → Prop
  requiresCanonicalAtAdmission : Request → Prop

def _root_.CWE.NoncanonicalURLPathsForAuthorization (m : URLAuthorizationOrder R U T)
    (n : Lookup R U) (r : R) : Prop :=
  m.webTarget r ∧ m.authorization.Applies r ∧ m.sequence.reliesOnPrecheck r ∧
  m.interpretation r = .unresolved ∧ n.expectsCanonical r ∧ ¬ n.requiresCanonicalAtAdmission r ∧
  n.usedKey r = some (m.canonical.transformation.input r) ∧
  ∃ d, n.decisionAt r (m.canonical.transformation.input r) = some d ∧ m.authorization.check r = some d

theorem resolved {m : URLAuthorizationOrder R U T} {n : Lookup R U} {r}
    (done : m.interpretation r = .resolved) : ¬ NoncanonicalURLPathsForAuthorization m n r := by
  rintro ⟨_, _, _, stage, _⟩
  cases stage.symm.trans done

theorem admitted {m : URLAuthorizationOrder R U T} {n : Lookup R U} {r}
    (checked : n.requiresCanonicalAtAdmission r) : ¬ NoncanonicalURLPathsForAuthorization m n r :=
  fun h => h.2.2.2.2.2.1 checked

theorem to_180 {m : URLAuthorizationOrder R U T} {n : Lookup R U} {r}
    (bad : NoncanonicalURLPathsForAuthorization m n r)
    (required : m.sequence.requiresTransformFirst r) (completed : m.canonical.transformation.Applied r)
    (later : m.sequence.CheckBeforeTransform r) : ValidateBeforeCanonicalize m.canonical m.sequence r := by
  obtain ⟨_, scope, relies, _, _, _, _, d, _, checked⟩ := bad
  exact ⟨(m.scopeBinding r).mpr scope, completed, required, relies, ⟨d, m.checkBinding r ▸ checked⟩, later⟩

theorem to_863 {m : URLAuthorizationOrder R U T} {n : Lookup R U} {r}
    (bad : NoncanonicalURLPathsForAuthorization m n r)
    (disagrees : ∀ d, n.decisionAt r (m.canonical.transformation.input r) = some d →
      ¬ m.authorization.DecisionCorrect r d) : IncorrectAuthorization m.authorization r := by
  obtain ⟨_, scope, _, _, _, _, _, d, lookedUp, checked⟩ := bad
  exact ⟨scope, d, checked, disagrees d lookedUp⟩

end CWE.URLNamespace
