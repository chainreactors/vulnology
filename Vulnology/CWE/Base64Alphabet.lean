import Vulnology.CWE.StandardCheck

namespace CWE.StandardCheck.Base64

structure Observation where
  required : Bool
  securityRelevant : Bool
  valid : Bool
  check : Option Bool
  deriving DecidableEq

/-- One approved gate on one complete, unpadded quantum in the referring
protocol. Its jurisdiction and security relevance come from the policy. -/
def Observation.model (o : Observation) : Model Unit Unit Unit Bool Unit where
  design := {
    behavior := fun _ => {
      inScope := fun _ => True
      specified := fun _ _ _ => True
      performs := fun _ _ _ result => result = o.check
      conforms := fun _ _ _ result => result = some o.valid }
    required := fun _ _ _ kind _ => kind = .technique ∧ o.required = true }
  securityRelevant := fun _ _ _ _ => o.securityRelevant = true

theorem violation_iff (o : Observation) :
    ImproperlyImplementedSecurityCheckForStandard o.model () ↔
      o.required = true ∧ o.securityRelevant = true ∧ o.check ≠ some o.valid := by
  constructor
  · rintro ⟨_, _, _, _, _, result, ⟨_, ⟨_, required⟩, relevant⟩, seen, wrong⟩
    refine ⟨required, relevant, fun correct => wrong ?_⟩
    change result = o.check at seen
    have present := seen.trans correct
    exact ⟨by simp [present], present⟩
  · rintro ⟨required, relevant, wrong⟩
    exact ⟨.technique, (), trivial, (), (), o.check, ⟨trivial, ⟨rfl, required⟩, relevant⟩,
      rfl, fun conforms => wrong conforms.2⟩

theorem wrong_check_without_caller_requirement :
    let m := (Observation.mk true true true (some false)).model
    ImproperlyImplementedSecurityCheckForStandard m () ∧
      ¬ ImproperFollowingOfSpecificationByCaller (m.caller (fun _ _ _ _ _ => False)) () := by
  refine ⟨(violation_iff _).mpr (by decide), ?_⟩
  exact SpecifiedBehavior.no_requirements_excludes_attribution (fun _ _ _ _ => id)

end CWE.StandardCheck.Base64
