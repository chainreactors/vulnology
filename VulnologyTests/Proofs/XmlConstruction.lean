import Vulnology.CWE.XmlConstruction

namespace VulnologyTests.Proofs.XmlConstruction

theorem case_91_to_74 : (
open CWE CWE.XMLConstruction in ∀ {I W M : Type} {m : Model I W M} {i : I}, XMLInjection m i → DownstreamInjection m.elements i
) :=
CWE.XMLConstruction.to_74

theorem case_91_other_grammar : (
open CWE CWE.XMLConstruction in let e : Assessment := ⟨true,true,false,⟨[],["blue"],[]⟩,⟨[],["green"],[]⟩,[.content]⟩; DownstreamInjection e.model.elements () ∧ ¬ XMLInjection e.model ()
) :=
CWE.XMLConstruction.different_grammar

theorem case_91_literal_preserved : (
open CWE CWE.XMLConstruction in ∀ {I W M : Type} {m : Model I W M} {i}, (∀ w o, m.elements.flow.produced i w → m.elements.flow.interpret w o → m.xmlReader w o → m.elements.intended i o) → ¬ XMLInjection m i
) :=
CWE.XMLConstruction.preserved

theorem case_91_syntax : (
open CWE CWE.XMLConstruction in let e : Assessment := ⟨true,true,true,⟨["leaf"],[],[]⟩,⟨["branch"],[],[]⟩,[.syntax]⟩; XMLInjection e.model ()
) :=
by decide

theorem case_91_content : (
open CWE CWE.XMLConstruction in let e : Assessment := ⟨true,true,true,⟨[],["blue"],[]⟩,⟨[],["green"],[]⟩,[.content]⟩; XMLInjection e.model ()
) :=
by decide

theorem case_91_commands : (
open CWE CWE.XMLConstruction in let e : Assessment := ⟨true,true,true,⟨[],[],["label-a"]⟩,⟨[],[],["label-b"]⟩,[.commands]⟩; XMLInjection e.model ()
) :=
by decide

theorem case_91_unrelated_effect : (
open CWE CWE.XMLConstruction in let e : Assessment := ⟨true,true,true,⟨[],["blue"],[]⟩,⟨[],["green"],[]⟩,[.syntax]⟩; ¬ XMLInjection e.model ()
) :=
by decide

end VulnologyTests.Proofs.XmlConstruction
