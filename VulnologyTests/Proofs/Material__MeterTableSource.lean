import Vulnology.Theories.Material
import Vulnology.CWE.MeterTableSource

namespace VulnologyTests.Proofs.Material__MeterTableSource

theorem meter_recorded_empty_uses : (
open CWE.Material CWE.MeterTable in ((Lean.fromJson? (material_json% "{\"entries\": [], \"returned\": []}") : Except String Lookup).isOk) = false ∧ ((Lean.fromJson? (material_json% "{\"entries\": [], \"returned\": [], \"used\": []}") : Except String Lookup).isOk) = true
) :=
by decide

end VulnologyTests.Proofs.Material__MeterTableSource
