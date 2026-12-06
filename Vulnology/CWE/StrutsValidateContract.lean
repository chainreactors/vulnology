import Vulnology.CWE.StrutsValidateDefinition
import Vulnology.Mod.CallerSpecification

namespace CWE.Struts.ValidateDefinition

variable {C M : Type}

/-- A deployment supplies the authority requiring a local override with
delegation. Its observed implementation is the exact optional call inventory. -/
def contract (m : ValidateDefinition C M) (required : CallerSpecification.Origin → Prop) :
    CallerSpecification.Model Unit Unit Unit (Option (List M)) Unit where
  behavior _ := {
    inScope _ := m.inScope
    specified _ _ _ := True
    performs _ _ _ implementation := implementation = m.superCalls
    conforms _ _ _ implementation := ∃ calls, implementation = some calls ∧ m.parentMethod ∈ calls }
  required _ _ _ origin _ := required origin

theorem required_iff (m : ValidateDefinition C M) (required : CallerSpecification.Origin → Prop) :
    ImproperFollowingOfSpecificationByCaller (m.contract required) () ↔
      StrutsIncompleteValidateMethod m ∧ ∃ origin, required origin := by
  constructor
  · rintro ⟨origin,_,scope,_,_,implementation,⟨_,req⟩,actual,wrong⟩
    change implementation = m.superCalls at actual
    subst implementation
    refine ⟨⟨scope, ?_⟩,origin,req⟩
    cases seen : m.superCalls with
    | none => simp [incomplete,seen]
    | some calls => exact (by simpa [incomplete,seen] using (fun hit => wrong ⟨calls,seen,hit⟩ : m.parentMethod ∉ calls))
  · rintro ⟨⟨scope,missing⟩,origin,req⟩
    refine ⟨origin,(),scope,(),(),m.superCalls,⟨trivial,req⟩,rfl,?_⟩
    rintro ⟨calls,seen,hit⟩
    exact (by simpa [incomplete,seen] using missing : m.parentMethod ∉ calls) hit

end CWE.Struts.ValidateDefinition
