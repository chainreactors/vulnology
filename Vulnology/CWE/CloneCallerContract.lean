import Vulnology.CWE.CloneResult
import Vulnology.Mod.CallerSpecification

namespace CWE.CloneBody

/-- A required caller contract covers precisely the normal returns of this
clone declaration. The host identifies the normative authority for this use. -/
def contract (m : CloneBody S) (required : CallerSpecification.Origin → Prop) :
    CallerSpecification.Model Unit Unit Unit (CloneResult S) Unit where
  behavior _ := {
    inScope _ := m.overridesClone = true
    specified _ _ _ := True
    performs _ _ _ r := r ∈ m.returns
    conforms _ _ _ r := r.producer ∈ r.superCloneResults }
  required _ _ _ authority _ := required authority

theorem required_iff (m : CloneBody S) (required : CallerSpecification.Origin → Prop) :
    ImproperFollowingOfSpecificationByCaller (m.contract required) () ↔
      (∃ authority, required authority) ∧ CloneMethodWithoutSuperClone m := by
  constructor
  · rintro ⟨a, _, scope, _, _, r, ⟨_, req⟩, observed, missing⟩
    exact ⟨⟨a, req⟩, scope, r, observed, missing⟩
  · rintro ⟨⟨a, req⟩, scope, r, observed, missing⟩
    exact ⟨a, (), scope, (), (), r, ⟨trivial, req⟩, observed, missing⟩

theorem without_requirement :
    ∃ m : CloneBody Nat, CloneMethodWithoutSuperClone m ∧
      ¬ ImproperFollowingOfSpecificationByCaller (m.contract (fun _ => False)) () :=
  ⟨_, discarded_result.1, fun h => ((required_iff ..).mp h).1.elim (fun _ absent => absent)⟩

end CWE.CloneBody
