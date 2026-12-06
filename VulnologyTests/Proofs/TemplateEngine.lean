import Vulnology.CWE.TemplateEngine

namespace VulnologyTests.Proofs.TemplateEngine

theorem case_1336_to_94 : (
open CWE CWE.DirectiveGrammar in ∀ {I W M S : Type} {g : Grammar I W M S} {c : CodeFlow I W M} {i}, TemplateEngineInjection g i → c.elements = g.elements → (∀ w o, g.context .template i w o → c.reaches i w (c.use i)) → CodeInjection c i
) :=
CWE.DirectiveGrammar.to_94

theorem case_1336_no_code_segment : (
open CWE CWE.DirectiveGrammar in ∀ (c : CodeFlow Unit Unit LiteralDelivery.Frame), (∀ w, ¬ c.reaches () w (c.use ())) → TemplateEngineInjection changed.grammar () ∧ ¬ CodeInjection c ()
) :=
CWE.DirectiveGrammar.no_generated_segment

theorem case_1336_placement : (
open CWE CWE.DirectiveGrammar in ∀ {I W M S Place : Type} (deploy : Place → Grammar I W M S) (left right : Place) (i : I), (deploy left).elements = (deploy right).elements → (∀ w o, (deploy left).context .template i w o ↔ (deploy right).context .template i w o) → (TemplateEngineInjection (deploy left) i ↔ TemplateEngineInjection (deploy right) i)
) :=
CWE.DirectiveGrammar.same_reading_at

theorem case_1336_no_browser_reader : (
open CWE CWE.DirectiveGrammar in ∀ {U : Type} (web : WebPageGeneration Unit Unit LiteralDelivery.Frame U), (∀ w u, ¬ web.servedTo w u) → TemplateEngineInjection changed.grammar () ∧ ¬ ImproperNeutralizationDuringWebPageGeneration web ()
) :=
CWE.DirectiveGrammar.no_browser_reader

end VulnologyTests.Proofs.TemplateEngine
