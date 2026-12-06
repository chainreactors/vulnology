import Vulnology.CWE.XmlQuery

namespace VulnologyTests.Proofs.XmlQuery

theorem case_643_changed_result : (
open CWE CWE.XMLQuery in Violation .xpath (⟨.xpath,true,true,true,true,["first"],["second"]⟩ : Observation).model ()
) :=
by decide

theorem case_643_internal_input : (
open CWE CWE.XMLQuery in ¬ Violation .xpath (⟨.xpath,false,true,true,true,["first"],["second"]⟩ : Observation).model ()
) :=
by decide

theorem case_643_fixed_expression : (
open CWE CWE.XMLQuery in ¬ Violation .xpath (⟨.xpath,true,false,true,true,["first"],["second"]⟩ : Observation).model ()
) :=
by decide

theorem case_643_no_xml_database : (
open CWE CWE.XMLQuery in ¬ Violation .xpath (⟨.xpath,true,true,false,true,["first"],["second"]⟩ : Observation).model ()
) :=
by decide

theorem case_643_ordinary_value : (
open CWE CWE.XMLQuery in ¬ Violation .xpath (⟨.xpath,true,true,true,false,["first"],["second"]⟩ : Observation).model ()
) :=
by decide

theorem case_643_preserved_result : (
open CWE CWE.XMLQuery in ¬ Violation .xpath (⟨.xpath,true,true,true,true,["first"],["first"]⟩ : Observation).model ()
) :=
by decide

theorem case_643_to_943 : (
open CWE CWE.XMLQuery in ∀ {I W M : Type} {m : Model I W M} {i : I}, XPathInjection m i → QueryInjection m.query i
) :=
CWE.XMLQuery.to_query

theorem case_643_to_91 : (
open CWE CWE.XMLQuery in ∀ {I W M : Type} {m : Model I W M} {i : I} (endpoint : XMLConstruction.Model I W M), XPathInjection m i → endpoint.elements = m.query.elements → (∀ w o, SpecialElementChange m.query.elements i w o → m.applies .xpath i w o → endpoint.context i w o) → XMLInjection endpoint i
) :=
fun endpoint bad same facet => CWE.XMLQuery.to_xml bad endpoint same facet

theorem case_643_without_xml_endpoint : (
open CWE CWE.XMLQuery in Violation .xpath (changed .xpath).model () ∧ ¬ XMLInjection (unobservedXML (changed .xpath)) ()
) :=
CWE.XMLQuery.no_xml_endpoint .xpath

theorem case_652_changed_result : (
open CWE CWE.XMLQuery in Violation .xquery (⟨.xquery,true,true,true,true,["first"],["second"]⟩ : Observation).model ()
) :=
by decide

theorem case_652_internal_input : (
open CWE CWE.XMLQuery in ¬ Violation .xquery (⟨.xquery,false,true,true,true,["first"],["second"]⟩ : Observation).model ()
) :=
by decide

theorem case_652_fixed_expression : (
open CWE CWE.XMLQuery in ¬ Violation .xquery (⟨.xquery,true,false,true,true,["first"],["second"]⟩ : Observation).model ()
) :=
by decide

theorem case_652_no_xml_database : (
open CWE CWE.XMLQuery in ¬ Violation .xquery (⟨.xquery,true,true,false,true,["first"],["second"]⟩ : Observation).model ()
) :=
by decide

theorem case_652_ordinary_value : (
open CWE CWE.XMLQuery in ¬ Violation .xquery (⟨.xquery,true,true,true,false,["first"],["second"]⟩ : Observation).model ()
) :=
by decide

theorem case_652_preserved_result : (
open CWE CWE.XMLQuery in ¬ Violation .xquery (⟨.xquery,true,true,true,true,["first"],["first"]⟩ : Observation).model ()
) :=
by decide

theorem case_652_to_943 : (
open CWE CWE.XMLQuery in ∀ {I W M : Type} {m : Model I W M} {i : I}, XQueryInjection m i → QueryInjection m.query i
) :=
CWE.XMLQuery.to_query

theorem case_652_to_91 : (
open CWE CWE.XMLQuery in ∀ {I W M : Type} {m : Model I W M} {i : I} (endpoint : XMLConstruction.Model I W M), XQueryInjection m i → endpoint.elements = m.query.elements → (∀ w o, SpecialElementChange m.query.elements i w o → m.applies .xquery i w o → endpoint.context i w o) → XMLInjection endpoint i
) :=
fun endpoint bad same facet => CWE.XMLQuery.to_xml bad endpoint same facet

theorem case_652_without_xml_endpoint : (
open CWE CWE.XMLQuery in Violation .xquery (changed .xquery).model () ∧ ¬ XMLInjection (unobservedXML (changed .xquery)) ()
) :=
CWE.XMLQuery.no_xml_endpoint .xquery

theorem case_643_not_xquery : (
open CWE CWE.XMLQuery in Violation .xpath (⟨.xpath,true,true,true,true,["first"],["second"]⟩ : Observation).model () ∧ ¬ Violation .xquery (⟨.xpath,true,true,true,true,["first"],["second"]⟩ : Observation).model ()
) :=
by decide

end VulnologyTests.Proofs.XmlQuery
