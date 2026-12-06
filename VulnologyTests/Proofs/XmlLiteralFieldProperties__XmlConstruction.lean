import Vulnology.CWE.XmlLiteralFieldProperties
import Vulnology.CWE.XmlConstruction

namespace VulnologyTests.Proofs.XmlLiteralFieldProperties__XmlConstruction

theorem case_91_field_round_trip : (
open CWE CWE.XMLConstruction in ∀ (slot : Fields.Slot) (value : List Char), Fields.decode slot value.length (Fields.encode slot value) = some value
) :=
CWE.XMLConstruction.Fields.round_trip

theorem case_91_field_boundaries : (
open CWE CWE.XMLConstruction in ∀ (slot : Fields.Slot) (value : List Char), '<' ∉ Fields.encode slot value ∧ (slot = .attribute → '"' ∉ Fields.encode slot value)
) :=
CWE.XMLConstruction.Fields.delimiters

end VulnologyTests.Proofs.XmlLiteralFieldProperties__XmlConstruction
