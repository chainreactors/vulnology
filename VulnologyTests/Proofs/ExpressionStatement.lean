import Vulnology.CWE.ExpressionStatement

namespace VulnologyTests.Proofs.ExpressionStatement

theorem case_917_to_74 : (
open CWE CWE.DirectiveGrammar in ∀ {I W M S : Type} {g : Grammar I W M S} {i}, ExpressionLanguageInjection g i → DownstreamInjection g.elements i
) :=
CWE.DirectiveGrammar.to_74

theorem case_917_other_downstream : (
open CWE CWE.DirectiveGrammar in let a := {changed with expression := false}; DownstreamInjection a.grammar.elements () ∧ ¬ ExpressionLanguageInjection a.grammar ()
) :=
CWE.DirectiveGrammar.other_downstream

theorem case_917_to_77 : (
open CWE CWE.DirectiveGrammar in ∀ {I W M S : Type} {g : Grammar I W M S} {c : CommandFlow I W M} {i}, ExpressionLanguageInjection g i → c.elements = g.elements → (∀ w o, g.context .expression i w o → c.interpretCommand (c.language i) w o) → CommandInjection c i
) :=
CWE.DirectiveGrammar.to_77

theorem case_917_no_command_reader : (
open CWE CWE.DirectiveGrammar in ∀ (c : CommandFlow Unit Unit LiteralDelivery.Frame), (∀ w o, ¬ c.interpretCommand (c.language ()) w o) → ExpressionLanguageInjection changed.grammar () ∧ ¬ CommandInjection c ()
) :=
CWE.DirectiveGrammar.no_command_reader

theorem case_917_second_pass : (
open CWE CWE.DirectiveGrammar in ∀ {I W M S W₂ M₂ S₂ : Type} {first : Grammar I W M S} {second : Grammar M W₂ M₂ S₂} {i w value} {delivered : I → W → M → Prop}, first.elements.flow.produced i w → first.elements.flow.interpret w (some value) → delivered i w value → ExpressionLanguageInjection second value → Reprocessed first second i delivered
) :=
CWE.DirectiveGrammar.later_pass

theorem case_917_no_second_pass : (
open CWE CWE.DirectiveGrammar in ∀ {I W M S W₂ M₂ S₂ : Type} (first : Grammar I W M S) (second : Grammar M W₂ M₂ S₂) (i : I) (delivered : I → W → M → Prop), (∀ w v, ¬ delivered i w v) → ¬ Reprocessed first second i delivered
) :=
CWE.DirectiveGrammar.no_later_pass

end VulnologyTests.Proofs.ExpressionStatement
