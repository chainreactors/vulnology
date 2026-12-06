import Vulnology.CWE.UserIntervention
import Vulnology.CWE.AuthorizationRules

namespace CWE

/-- The parent check is the applicable authorization for this action. A
correct check of that policy entails consultation before this action proceeds. -/
theorem missingInteraction_implies_improperAuthorization [DecidableEq U] [DecidableEq A]
    (e : HumanAuthorization U A) (a : Authorization A) (step : Nat)
    (proceeded : e.proceededAt = some step) (applies : a.Applies e.operation)
    (sameCheck : a.CheckCorrect e.operation → e.prior step = true)
    (missing : MissingUserInteraction e) : ImproperAuthorization a e.operation := by
  have absent : e.prior step = false := by simpa [proceeded] using missing.2.2
  exact ⟨applies, fun h => Bool.noConfusion (absent.symm.trans (sameCheck h))⟩

/-- An independent correct automatic entitlement check can coexist with a
missing human consultation about the same action. -/
theorem independentCheck_boundary :
    ∃ (e : HumanAuthorization Nat Unit) (a : Authorization Unit),
      MissingUserInteraction e ∧ a.Applies e.operation ∧ ¬ ImproperAuthorization a e.operation := by
  let a : Authorization Unit := ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩,
    fun _ => True, fun _ => some true⟩
  refine ⟨⟨1, [], (), true, true, some 1, []⟩, a, by decide, ⟨trivial, trivial⟩, ?_⟩
  exact correctAuthorization_excludes_improperAuthorization ⟨true, rfl, fun _ => trivial, fun _ => rfl⟩

end CWE
