import Vulnology.CWE.CWE117LogNeutralization
import Vulnology.CWE.SpecialElementUseBridges

namespace CWE.LogNeutralization

theorem writtenRecord_changesStructure
    {log : LogNeutralization Input Wire Meaning Token Destination}
    {encoding : OutputEncoding Input Wire Meaning Shape} {input record outcome}
    (wrong : ImproperLogNeutralization log input)
    (same : encoding.flow = log.use.boundary.elements.flow)
    (bound : ∀ wire destination, log.use.boundary.elements.flow.produced input wire →
      log.written input wire destination → wire = record)
    (interpreted : encoding.flow.interpret record outcome)
    (changed : encoding.structureOf outcome ≠ some (encoding.intendedStructure input)) :
    ImproperOutputEncoding encoding input := by
  obtain ⟨scope, _, _, _, destination, wire, use, start, length, _, written, residual, _⟩ := wrong
  obtain rfl := bound wire destination residual.1 written
  exact residual_with_structure_change_implies_output_encoding same scope residual interpreted changed

end CWE.LogNeutralization
