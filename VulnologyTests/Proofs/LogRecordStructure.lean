import Vulnology.CWE.LogRecordStructure

namespace VulnologyTests.Proofs.LogRecordStructure

theorem case_117_to_116_bound_log_record_changes_the_declared_message_structure : (
open CWE in ∀ {I W M T D S : Type} {log : LogNeutralization I W M T D} {enc : OutputEncoding I W M S}
    {input record outcome}, ImproperLogNeutralization log input → enc.flow = log.use.boundary.elements.flow →
    (∀ wire dest, log.use.boundary.elements.flow.produced input wire → log.written input wire dest → wire = record) →
    enc.flow.interpret record outcome → enc.structureOf outcome ≠ some (enc.intendedStructure input) →
    ImproperOutputEncoding enc input
) :=
open CWE in fun wrong same bound interpreted changed => LogNeutralization.writtenRecord_changesStructure wrong same bound interpreted changed

end VulnologyTests.Proofs.LogRecordStructure
