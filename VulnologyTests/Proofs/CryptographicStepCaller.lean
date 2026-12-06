import Vulnology.CWE.CryptographicStepCaller

namespace VulnologyTests.Proofs.CryptographicStepCaller

theorem case_325_to_573 : (
open CWE CWE.CryptographicSteps in ∀ {S G : Type} [DecidableEq S] {m : CryptographicSteps S G} {binding : CallerSpecification.Origin → Prop}, MissingCryptographicStep m → (∃ origin, binding origin) → ImproperFollowingOfSpecificationByCaller (m.contract binding) ()
) :=
@CWE.CryptographicSteps.to_caller

end VulnologyTests.Proofs.CryptographicStepCaller
