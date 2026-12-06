import Vulnology.CWE.UrlPolicyNamespace
import Vulnology.CWE.UrlAuthorizationPreview

namespace CWE.URLNamespace.Examples
open URLAuthorizationOrder

def publicLookup (e : Preview) : Lookup Unit String where
  usedKey _ := some e.address
  decisionAt _ key := some (key == e.address)
  expectsCanonical _ := True
  requiresCanonicalAtAdmission _ := False

/-- A public label can receive the intended decision even with the wrong
namespace key. Omitting resolution supplies no later canonicalization. -/
theorem public_label (configured delivered : Prop) :
    let e := URLAuthorizationOrder.Examples.omitted
    let m := e.model configured delivered
    NoncanonicalURLPathsForAuthorization m (publicLookup e) () ∧
      ¬ IncorrectAuthorization m.authorization () ∧
      ¬ ValidateBeforeCanonicalize m.canonical m.sequence () := by
  dsimp only
  refine ⟨⟨rfl, ⟨trivial, rfl⟩, rfl, rfl, trivial, id, rfl, true, rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨_, d, checked, mismatch⟩
    change some true = some d at checked
    cases Option.some.inj checked
    exact mismatch Iff.rfl
  · rintro ⟨_, performed, _⟩
    exact Bool.noConfusion performed.1

end CWE.URLNamespace.Examples
