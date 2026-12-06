import Vulnology.CWE.RegisterForecast

namespace VulnologyTests.Proofs.RegisterForecast

theorem case_1241_no_output : (
open CWE.PrngRegister in ¬ forecast ⟨[],fun _ => true,true⟩ true
) :=
by decide

theorem case_1241_forecast_consistency : (
open CWE.PrngRegister in ∀ t, exact.shortfall t ↔ consistent t
) :=
CWE.PrngRegister.exact_iff

end VulnologyTests.Proofs.RegisterForecast
