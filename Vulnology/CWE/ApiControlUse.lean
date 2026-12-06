import Vulnology.CWE.ApiControlContract
import Vulnology.Mod.CallerSpecification

namespace CWE.APIControl

/-- A caller context identifies the API and parameter selected by the contract.
A supplied value records a real call at the same occurrence. -/
def callerBehavior (c : APIControl V) (called : O → V → Prop) : SpecifiedBehavior.Model O Unit Unit V where
  inScope _ := True
  specified _ _ _ := c.designated.isSome
  performs o _ _ v := called o v
  conforms _ _ _ v := c.designated = some v

theorem required_call_outside {c : APIControl V} {called : O → V → Prop} {o : O} {actual : V}
    (contract : UndefinedBehaviorForInputToAPI c) (call : called o actual) (possible : c.admissible actual)
    (wrong : c.designated ≠ some actual) (m : CallerSpecification.Model O Unit Unit V S)
    (standard : CallerSpecification.Origin) (spec : S) (same : m.behavior spec = c.callerBehavior called)
    (required : m.required o () () standard spec) :
    c.behavior actual = .undefined ∧ ImproperFollowingOfSpecificationByCaller m o := by
  obtain ⟨v, designated, _, _, outside⟩ := contract
  refine ⟨outside actual possible (fun h => wrong (h ▸ designated)), standard, spec, ?_⟩
  refine ⟨?_, (), (), actual, ⟨?_, required⟩, ?_, ?_⟩
  · change (m.behavior spec).inScope o
    rw [same]
    trivial
  · change (m.behavior spec).specified o () ()
    simp [same, callerBehavior, designated]
  · change (m.behavior spec).performs o () () actual
    simpa [same, callerBehavior] using call
  · change ¬ (m.behavior spec).conforms o () () actual
    simpa [same, callerBehavior] using wrong

theorem guarded_call_without_caller_violation :
    ∃ (c : APIControl Bool) (m : CallerSpecification.Model Unit Unit Unit Bool Unit),
      UndefinedBehaviorForInputToAPI c ∧ m.required () () () .protocol () ∧
      (m.behavior ()).performs () () () true ∧ ¬ ImproperFollowingOfSpecificationByCaller m () := by
  obtain ⟨c, contract, selected, _⟩ := guarded_calls_can_satisfy true
  let m : CallerSpecification.Model Unit Unit Unit Bool Unit :=
    ⟨fun _ => c.callerBehavior (fun _ v => v = true), fun _ _ _ _ _ => True⟩
  refine ⟨c, m, contract, trivial, rfl, SpecifiedBehavior.conforming_required_behaviors_exclude_violation ?_⟩
  intro _ _ _ _ actual _ _ supplied
  change actual = true at supplied
  exact supplied ▸ selected

end CWE.APIControl
