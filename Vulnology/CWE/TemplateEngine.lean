import Vulnology.CWE.DirectiveGrammar
import Vulnology.CWE.WebPageGeneration

namespace CWE.DirectiveGrammar

variable {I W M S : Type}

theorem to_94 {g : Grammar I W M S} {c : CodeFlow I W M} {i} (h : TemplateEngineInjection g i)
    (same : c.elements = g.elements) (generated : ∀ w o, g.context .template i w o → c.reaches i w (c.use i)) :
    CodeInjection c i := by
  unfold CodeInjection
  rw [same]
  exact in_context h generated

theorem no_generated_segment (c : CodeFlow Unit Unit LiteralDelivery.Frame) (absent : ∀ w, ¬ c.reaches () w (c.use ())) :
    TemplateEngineInjection changed.grammar () ∧ ¬ CodeInjection c () := by
  refine ⟨peer_overlap.2,?_⟩
  rintro ⟨_,_,_,_,wire,_,_,reached⟩
  exact absent wire reached

theorem same_reading_at {Place : Type} (deploy : Place → Grammar I W M S) (left right : Place) (i : I)
    (same : (deploy left).elements = (deploy right).elements)
    (role : ∀ w o, (deploy left).context .template i w o ↔ (deploy right).context .template i w o) :
    TemplateEngineInjection (deploy left) i ↔ TemplateEngineInjection (deploy right) i := by
  constructor
  · intro h
    unfold TemplateEngineInjection Failure
    rw [← same]
    exact in_context h (fun w o found => (role w o).mp found)
  · intro h
    unfold TemplateEngineInjection Failure
    rw [same]
    exact in_context h (fun w o found => (role w o).mpr found)

theorem no_browser_reader {U : Type} (web : WebPageGeneration Unit Unit LiteralDelivery.Frame U)
    (absent : ∀ w u, ¬ web.servedTo w u) :
    TemplateEngineInjection changed.grammar () ∧ ¬ ImproperNeutralizationDuringWebPageGeneration web () := by
  refine ⟨peer_overlap.2,?_⟩
  rintro ⟨_,_,_,_,w,_,_,_,reader,_,_,_,served,_⟩
  exact absent w reader served

end CWE.DirectiveGrammar
