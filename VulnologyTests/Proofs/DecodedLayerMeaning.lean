import Vulnology.CWE.DecodedLayerMeaning

namespace VulnologyTests.Proofs.DecodedLayerMeaning

theorem case_174_to_172_second_pass_changes_final_layer_bytes : (
open CWE CWE.UrlDecodingRuntime in ∀ {execution origin first second terminal}, DoubleDecodingOfSameData (model execution) origin →
  execution.events = [first, second] → second.source = .decoded 0 → 0 < second.occurrence →
  first.output = second.input → terminal origin first.layer first.dialect → second.input ≠ second.output →
  ImproperEncodingOrDecoding (terminalCoding execution terminal) second
) :=
open CWE CWE.UrlDecodingRuntime in fun repeated trace linked later consumed complete changed => repeatedDecoding_changesTerminalMeaning repeated trace linked later consumed complete changed

end VulnologyTests.Proofs.DecodedLayerMeaning
