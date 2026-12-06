import Vulnology.CWE.PowerConsumption

namespace VulnologyTests.Proofs.PowerConsumption

theorem case_920_replenished_unmetered : (
∀ {C W U : Type} (m : CWE.PowerRestriction C W U) (c : C), m.autoReplenishes c → ¬m.financiallyRestricted c → ¬CWE.ImproperRestrictionOfPowerConsumption m c
) :=
@CWE.PowerRestriction.replenished_without_financial_limit

theorem case_920_financial_restriction : (
∀ {C W U : Type} (m : CWE.PowerRestriction C W U) (c : C), m.operates c → m.financiallyRestricted c → m.Fails c → CWE.ImproperRestrictionOfPowerConsumption m c
) :=
@CWE.PowerRestriction.billing_independent

end VulnologyTests.Proofs.PowerConsumption
