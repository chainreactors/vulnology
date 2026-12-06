import Vulnology.Theories.ClaimObservation
import Vulnology.Theories.SpecifiedBehavior

namespace ClaimObservation

/-- Each approved claim is a mandatory exact assertion about its named aspect.
The caller must independently establish that these claims are specifications;
arbitrary comments and design statements are not made normative here. -/
def specifiedBehavior {Portion Aspect Value Site : Type}
    (claims : List (Claim Portion Aspect Value Site)) (behavior : Behavior Portion Aspect Value) :
    SpecifiedBehavior.Model Unit Portion (Claim Portion Aspect Value Site) Value where
  inScope _ := True
  specified _ portion claim := claim ∈ claims ∧ claim.portion = portion
  performs _ portion claim actual := portion = behavior.portion ∧ behavior.observe claim.aspect = some actual
  conforms _ _ claim actual := claim.value = actual

theorem specification_violation_iff_contradicted {Portion Aspect Value Site : Type}
    [DecidableEq Portion] [DecidableEq Value]
    (claims : List (Claim Portion Aspect Value Site)) (behavior : Behavior Portion Aspect Value) :
    SpecifiedBehavior.Violation (specifiedBehavior claims behavior) () ↔ Contradicted claims behavior := by
  constructor
  · rintro ⟨_, portion, claim, actual, ⟨member, same⟩, ⟨selected, observed⟩, different⟩
    exact ⟨claim, member, (claim.contradicted_iff behavior).mpr
      ⟨same.trans selected, actual, observed, different⟩⟩
  · rintro ⟨claim, member, contrary⟩
    rcases (claim.contradicted_iff behavior).mp contrary with ⟨same, actual, observed, different⟩
    exact ⟨True.intro, claim.portion, claim, actual, ⟨member, rfl⟩, ⟨same, observed⟩, different⟩

end ClaimObservation
