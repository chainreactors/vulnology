import Vulnology.CWE.InsecureDefaultInitialization

namespace VulnologyTests.Proofs.InsecureDefaultInitialization

theorem case_1188_value_secure : (
∀ {R O V : Type} (p : CWE.DefaultSettingPolicy R O V) (e : CWE.AppliedSetting R O V), p.secure e.resource e.value → ¬ CWE.InitializationOfResourceWithInsecureDefault p e
) :=
@CWE.DefaultSettingPolicy.secure_value

end VulnologyTests.Proofs.InsecureDefaultInitialization
