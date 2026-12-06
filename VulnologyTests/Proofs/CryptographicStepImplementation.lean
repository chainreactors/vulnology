import Vulnology.CWE.CryptographicStepImplementation

namespace VulnologyTests.Proofs.CryptographicStepImplementation

theorem case_325_to_1240 : (
open CWE CWE.CryptographicSteps in ∀ {S G P A I B : Type} [DecidableEq S] {m : CryptographicSteps S G} {u : PrimitiveImplementation.Use P A I B} {s : PrimitiveImplementation P A I} {std : B} (duties : List S), MissingCryptographicStep m → u.need = some s.primitive → u.selected = some s → std ∈ u.applicable → (∀ step ∈ m.required, step ∈ duties) → UseOfCryptographicPrimitiveWithRiskyImplementation u (m.findings s std duties)
) :=
@CWE.CryptographicSteps.to_primitive

end VulnologyTests.Proofs.CryptographicStepImplementation
