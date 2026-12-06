import Vulnology.CWE.CryptographicSteps
import Vulnology.Mod.CallerSpecification

namespace CWE.CryptographicSteps

def contract {S G : Type} (m : CryptographicSteps S G) (binding : CallerSpecification.Origin → Prop) :
    CallerSpecification.Model Unit S Unit (List S) Unit where
  behavior _ := {
    inScope _ := True
    specified _ step _ := step ∈ m.required
    performs _ _ _ actual := actual = m.implemented
    conforms _ step _ actual := step ∈ actual }
  required _ _ _ origin _ := binding origin

theorem to_caller {S G : Type} [DecidableEq S] {m : CryptographicSteps S G}
    {binding : CallerSpecification.Origin → Prop} (bad : MissingCryptographicStep m)
    (applies : ∃ origin, binding origin) : ImproperFollowingOfSpecificationByCaller (m.contract binding) () := by
  obtain ⟨s,required,missing⟩ := bad.1
  obtain ⟨origin,bound⟩ := applies
  exact ⟨origin,(),trivial,s,(),m.implemented,⟨required,bound⟩,rfl,missing⟩

theorem no_caller_contract {S G : Type} (m : CryptographicSteps S G) :
    ¬ ImproperFollowingOfSpecificationByCaller (m.contract (fun _ => False)) () :=
  SpecifiedBehavior.no_requirements_excludes_attribution (fun _ _ _ _ => id)

end CWE.CryptographicSteps
