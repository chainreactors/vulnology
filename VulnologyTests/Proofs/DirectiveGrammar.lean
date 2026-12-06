import Vulnology.CWE.DirectiveGrammar

namespace VulnologyTests.Proofs.DirectiveGrammar

theorem case_917_1336_same_reader : (
open CWE CWE.DirectiveGrammar in ExpressionLanguageInjection changed.grammar () ∧ TemplateEngineInjection changed.grammar ()
) :=
CWE.DirectiveGrammar.peer_overlap

theorem case_917_expression_only : (
open CWE CWE.DirectiveGrammar in let a := {changed with template := false}; ExpressionLanguageInjection a.grammar () ∧ ¬ TemplateEngineInjection a.grammar ()
) :=
CWE.DirectiveGrammar.expression_only

theorem case_1336_template_only : (
open CWE CWE.DirectiveGrammar in let a := {changed with expression := false}; TemplateEngineInjection a.grammar () ∧ ¬ ExpressionLanguageInjection a.grammar ()
) :=
CWE.DirectiveGrammar.template_only

theorem case_917_same_control : (
open CWE CWE.DirectiveGrammar in let a := {changed with decoded := ⟨changed.intended.control,["B"]⟩}; ¬ ExpressionLanguageInjection a.grammar ()
) :=
by decide

theorem case_917_no_upstream : (
open CWE CWE.DirectiveGrammar in let a := {changed with external := false}; ¬ ExpressionLanguageInjection a.grammar ()
) :=
by decide

theorem case_917_no_construction : (
open CWE CWE.DirectiveGrammar in let a := {changed with constructed := false}; ¬ ExpressionLanguageInjection a.grammar ()
) :=
by decide

theorem case_917_no_special : (
open CWE CWE.DirectiveGrammar in let a := {changed with special := false}; ¬ ExpressionLanguageInjection a.grammar ()
) :=
by decide

theorem case_1336_same_control : (
open CWE CWE.DirectiveGrammar in let a := {changed with decoded := ⟨changed.intended.control,["B"]⟩}; ¬ TemplateEngineInjection a.grammar ()
) :=
by decide

theorem case_1336_no_upstream : (
open CWE CWE.DirectiveGrammar in let a := {changed with external := false}; ¬ TemplateEngineInjection a.grammar ()
) :=
by decide

theorem case_1336_no_construction : (
open CWE CWE.DirectiveGrammar in let a := {changed with constructed := false}; ¬ TemplateEngineInjection a.grammar ()
) :=
by decide

theorem case_1336_no_special : (
open CWE CWE.DirectiveGrammar in let a := {changed with special := false}; ¬ TemplateEngineInjection a.grammar ()
) :=
by decide

end VulnologyTests.Proofs.DirectiveGrammar
