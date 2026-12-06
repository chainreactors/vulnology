import Vulnology.Theories.Material
import Vulnology.CWE.RecordIntegritySource

namespace VulnologyTests.Proofs.Material__RecordIntegritySource

theorem integrity_explicit_receiver_return : (
open CWE.Material CWE.RecordIntegrity in ((Lean.fromJson? (material_json% "{\"sent\": [22], \"received\": [22], \"comparisons\": []}") : Except String Trial).isOk) = false ∧ ((Lean.fromJson? (material_json% "{\"sent\": [22], \"received\": [22], \"comparisons\": [], \"delivered\": null}") : Except String Trial).isOk) = true
) :=
by decide

end VulnologyTests.Proofs.Material__RecordIntegritySource
